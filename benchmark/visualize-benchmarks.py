#!/usr/bin/env python3
"""
Measure and plot the DPLL loggers in a random-k-sat.py run.

    python benchmark/visualize-benchmarks.py <run>             # metrics + plots
    python benchmark/visualize-benchmarks.py <run> --verify    # + drat-trim

Reads   <run>/results.csv, <run>/run.json, <run>/cnf/, <run>/proofs/<logger>/
Writes  <run>/metrics.csv   one row per (formula, logger), with drat-trim results (--verify)
        <run>/summary.csv   one row per (logger, k, n, m): counts and medians
        <run>/plots/*.png   one figure per metric, see METRICS
        With --solvers A B, the same files go in <run>/subsets/A+B/ instead.

METRICS (every one is plotted: one row of panels per k, one panel per n,
one line per logger, the median at each clause/variable ratio)

    solve_time        solve time (s), as the logger reports SAT and UNSAT
    wall_time         whole process time (s): startup,      SAT and UNSAT
                      parsing, writing the proof
    tree_nodes        DPLL search tree nodes                SAT and UNSAT   C solvers
    failed_literals   literals found by failed literal      SAT and UNSAT   C solvers
                      detection
    hbr_clauses       clauses learned by hyper binary       SAT and UNSAT   C solvers,
                      resolution                                            up-fld-hbr
    skipped_resolution  share of inner nodes whose refutation  SAT and UNSAT  resolution
                      reused a child's instead of a new                       loggers only
                      resolvent (failed paths prints a
                      placeholder 0, so it isn't plotted)
    lemmas_logged     lemmas in the DRAT proof              UNSAT
    proof_literals    literals in the DRAT proof            UNSAT
    core_lemmas       lemmas drat-trim needed (core)        UNSAT           --verify
    lemmas_removed    logged - core: lemmas drat-trim       UNSAT           --verify
                      found unnecessary
    removed_share     lemmas_removed / lemmas_logged        UNSAT           --verify
    check_time        drat-trim verification time (s)       UNSAT           --verify

Also: phase_transition (P(UNSAT) by ratio), cactus (formulas solved within a
time limit), and overview (the headline metrics at the largest n of each k).

Medians cover finished formulas only. Near a logger's "too hard" point its
hardest formulas time out and drop out, so check the timeout counts in
summary.csv before comparing loggers there.
"""

import argparse
import csv
import json
import os
import re
import statistics
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
THRESHOLDS = {2: 1.0, 3: 4.267, 4: 9.931, 5: 21.117, 6: 43.37, 7: 87.79}

# name -> (row field, title, unit, rows it is taken over, log scale)
METRICS = {
    "solve_time": ("time_s", "Solve time", "seconds", "finished", True),
    "wall_time": ("wall_s", "Wall time (whole process)", "seconds", "finished", True),
    "tree_nodes": ("tree_nodes", "Search tree nodes", "nodes", "finished", True),
    "failed_literals": ("failed_literals", "Failed literals found", "literals", "finished", True),
    "hbr_clauses": ("hbr_clauses", "Clauses learned by hyper binary resolution", "clauses",
                    "finished", True),
    "skipped_resolution": ("skipped_resolution_rate",
                           "Inner nodes reusing a child's refutation",
                           "skipped / inductive steps", "finished", False),
    "lemmas_logged": ("logged_lemmas", "Lemmas logged", "lemmas", "unsat", True),
    "proof_literals": ("proof_literals", "Proof size", "literals", "unsat", True),
    "core_lemmas": ("core_lemmas", "Core lemmas (drat-trim)", "lemmas", "unsat", True),
    "lemmas_removed": ("removed_lemmas", "Lemmas removed by drat-trim", "lemmas", "unsat", True),
    "removed_share": ("removed_frac", "Share of logged lemmas removed by drat-trim",
                      "removed / logged", "unsat", False),
    "check_time": ("check_s", "drat-trim verification time", "seconds", "unsat", True),
}

NUMERIC = ("k", "n", "m", "ratio", "distance", "step", "seed", "time_s", "wall_s", "tree_nodes",
           "failed_literals", "hbr_clauses", "logged_lemmas", "proof_literals", "skipped_resolution_rate")
TIMED_OUT = ("TIMEOUT", "PROOF_LIMIT")  # PROOF_LIMIT: stopped for writing too large a proof


# --------------------------------------------------------------------------
# Loading
# --------------------------------------------------------------------------

def _num(x):
    if x in ("", None):
        return None
    try:
        return int(x)
    except ValueError:
        try:
            return float(x)
        except ValueError:
            return x


def load_run(run_dir):
    """(rows, info): results.csv with numbers converted, and run.json."""
    run_dir = Path(run_dir)
    with open(run_dir / "results.csv") as f:
        rows = list(csv.DictReader(f))
    for r in rows:
        for key in NUMERIC:
            r[key] = _num(r.get(key))
    info_path = run_dir / "run.json"
    info = json.loads(info_path.read_text()) if info_path.exists() else {}
    if "solvers" not in info:  # order of first appearance
        info["solvers"] = [{"label": l} for l in dict.fromkeys(r["solver"] for r in rows)]
    # thresholds by k (older runs stored one k and one threshold)
    th = info.get("thresholds") or ({str(info["k"]): info["threshold"]}
                                    if "threshold" in info else {})
    info["thresholds"] = {int(k): v for k, v in th.items()}
    for k in {r["k"] for r in rows}:
        info["thresholds"].setdefault(k, THRESHOLDS.get(k))
    return rows, info


# --------------------------------------------------------------------------
# Proof measurements
# --------------------------------------------------------------------------

def proof_size(path):
    """(lemmas, literals) in a DRAT proof, ignoring deletion lines."""
    lemmas = literals = 0
    with open(path) as f:
        for line in f:
            if line.startswith("d") or not line.strip():
                continue
            lemmas += 1
            literals += len(line.split()) - 1
    return lemmas, literals


def find_drat_trim():
    """DRAT_TRIM env var, else <repo>/bin/drat-trim, else drat-trim on PATH."""
    if os.environ.get("DRAT_TRIM"):
        return os.environ["DRAT_TRIM"]
    candidate = REPO / "bin" / "drat-trim"
    if candidate.exists():
        return str(candidate)
    from shutil import which
    return which("drat-trim")


_LEMMAS_RE = re.compile(r"^c (\d+) of (\d+) lemmas in core")


def drat_trim_check(cnf_path, proof_path, drat_trim, timeout=60):
    """Check one proof with drat-trim.

    verdict      VERIFIED, TIMEOUT (ran out of checking time) or FAILED (anything else,
                 including a crash: drat-trim can segfault on bad proofs)
    check_s      wall-clock checking time
    core_lemmas  lemmas drat-trim needed (= trimmed proof length)
    """
    start = time.perf_counter()
    try:
        proc = subprocess.run([drat_trim, str(cnf_path), str(proof_path), "-t", str(int(timeout))],
                              capture_output=True, timeout=timeout + 5)
    except subprocess.TimeoutExpired:
        return {"verdict": "TIMEOUT", "check_s": timeout, "core_lemmas": None}
    elapsed = time.perf_counter() - start
    out = proc.stdout.decode(errors="replace").replace("\r", "\n")
    status = next((l for l in out.splitlines() if l.startswith("s ")), None)
    if status == "s VERIFIED" and proc.returncode == 0:
        verdict = "VERIFIED"
    elif status == "s TIMEOUT":
        verdict = "TIMEOUT"
    else:
        verdict = "FAILED"
    core = next((int(mt.group(1)) for l in out.splitlines() if (mt := _LEMMAS_RE.match(l))), None)
    return {"verdict": verdict, "check_s": round(elapsed, 4),
            "core_lemmas": core if verdict == "VERIFIED" else None}


def proof_path(run_dir, row):
    return Path(run_dir) / "proofs" / row["solver"] / f"{row['id']}.drat"


def measure(run_dir, rows, verify=False, drat_trim=None, jobs=4, timeout=60):
    """Fill in proof sizes, and with `verify` the drat-trim results, of every UNSAT row
    with a proof. drat-trim's own lemma total counts one more than the file holds, so
    the share removed is taken against the lemmas logged."""
    unsat = [r for r in rows if r["status"] == "UNSAT" and proof_path(run_dir, r).exists()]
    for r in unsat:
        if r.get("logged_lemmas") is None or r.get("proof_literals") is None:
            r["logged_lemmas"], r["proof_literals"] = proof_size(proof_path(run_dir, r))
    if verify:
        def check(r):
            return r, drat_trim_check(Path(run_dir) / "cnf" / f"{r['id']}.cnf",
                                      proof_path(run_dir, r), drat_trim, timeout)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for r, res in pool.map(check, unsat):
                r.update(res)
                if res["core_lemmas"] is not None and r["logged_lemmas"]:
                    r["removed_lemmas"] = max(0, r["logged_lemmas"] - res["core_lemmas"])
                    r["removed_frac"] = round(r["removed_lemmas"] / r["logged_lemmas"], 4)
    return rows


# --------------------------------------------------------------------------
# Aggregation
# --------------------------------------------------------------------------

def _median(xs):
    xs = [x for x in xs if x is not None]
    return statistics.median(xs) if xs else None


def summarize(rows):
    """One row per (solver, k, n, m): counts and the median of every metric."""
    groups = {}
    for r in rows:
        groups.setdefault((r["solver"], r["k"], r["n"], r["m"]), []).append(r)
    out = []
    for (solver, k, n, m), rs in groups.items():
        pools = {"finished": [r for r in rs if r["status"] in ("SAT", "UNSAT")],
                 "unsat": [r for r in rs if r["status"] == "UNSAT"]}
        s = {"solver": solver, "k": k, "n": n, "m": m, "ratio": round(m / n, 4),
             "count": len(rs), "sat": sum(r["status"] == "SAT" for r in rs),
             "unsat": len(pools["unsat"]), "timeout": sum(r["status"] in TIMED_OUT for r in rs),
             "error": sum(r["status"] == "ERROR" for r in rs)}
        for name, (field, _, _, pool, _) in METRICS.items():
            s[f"median_{name}"] = _median([r.get(field) for r in pools[pool]])
        checked = [r for r in pools["unsat"] if "verdict" in r]
        if checked:
            for v in ("VERIFIED", "TIMEOUT", "FAILED"):
                s[f"check_{v.lower()}"] = sum(r["verdict"] == v for r in checked)
        out.append(s)
    return out


def phase_transition(rows):
    """P(UNSAT) per (k, n, m), from every formula some logger finished.
    (Loggers that disagree are reported by random-k-sat.py; any UNSAT wins here.)"""
    by_formula = {}
    for r in rows:
        if r["status"] in ("SAT", "UNSAT"):
            key = (r["k"], r["n"], r["m"], r["id"])
            by_formula[key] = by_formula.get(key) is True or r["status"] == "UNSAT"
    groups = {}
    for (k, n, m, _), is_unsat in by_formula.items():
        groups.setdefault((k, n, m), []).append(is_unsat)
    return [{"k": k, "n": n, "m": m, "ratio": round(m / n, 4),
             "p_unsat": round(sum(v) / len(v), 4), "formulas": len(v)}
            for (k, n, m), v in sorted(groups.items())]


def overall(rows, solvers):
    """One line per logger over the whole run."""
    table = []
    for s in solvers:
        rs = [r for r in rows if r["solver"] == s]
        unsat = [r for r in rs if r["status"] == "UNSAT"]
        cored = [r for r in unsat if r.get("core_lemmas") is not None and r.get("logged_lemmas")]
        logged = sum(r["logged_lemmas"] for r in cored)
        table.append({
            "solver": s, "runs": len(rs),
            "solved": sum(r["status"] in ("SAT", "UNSAT") for r in rs),
            "unsat": len(unsat),
            "timeout": sum(r["status"] in TIMED_OUT for r in rs),
            "error": sum(r["status"] == "ERROR" for r in rs),
            "time_s": round(sum(r["time_s"] or 0 for r in rs if r["status"] in ("SAT", "UNSAT")), 3),
            "logged": sum(r.get("logged_lemmas") or 0 for r in unsat),
            "core": sum(r["core_lemmas"] for r in cored) if cored else None,
            "removed_pct": round(100 * (1 - sum(r["core_lemmas"] for r in cored) / logged), 1)
            if logged else None,
            "verified": sum(r.get("verdict") == "VERIFIED" for r in unsat),
            "check_timeout": sum(r.get("verdict") == "TIMEOUT" for r in unsat),
            "failed": sum(r.get("verdict") == "FAILED" for r in unsat),
            "checked": sum("verdict" in r for r in unsat),
        })
    return table


def write_csv(path, rows):
    fields = []
    for r in rows:
        fields += [k for k in r if k not in fields]
    with open(path, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        w.writerows(rows)


def print_overall(table):
    w = max([len("logger")] + [len(t["solver"]) for t in table])
    print(f"{'logger':<{w}}  {'solved':>9} {'UNSAT':>6} {'T/O':>5} {'ERR':>4} {'time s':>8}"
          f"  {'logged':>10} {'core':>10} {'removed':>8}  {'verified':>9}")
    for t in table:
        ver = f"{t['verified']}/{t['checked']}" if t["checked"] else "-"
        core = "-" if t["core"] is None else t["core"]
        removed = "-" if t["removed_pct"] is None else f"{t['removed_pct']}%"
        print(f"{t['solver']:<{w}}  {t['solved']:>4}/{t['runs']:<4} {t['unsat']:>6} "
              f"{t['timeout']:>5} {t['error']:>4} {t['time_s']:>8.2f}  {t['logged']:>10} "
              f"{core:>10} {removed:>8}  {ver:>9}")


# --------------------------------------------------------------------------
# Plots
# --------------------------------------------------------------------------

# Categorical colors in fixed order: logger i always gets SERIES[i].
SERIES = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100",
          "#e87ba4", "#008300", "#6250d6", "#e34948"]
SURFACE, INK, INK_2, GRID = "#fcfcfb", "#0b0b0b", "#52514e", "#e4e3df"
RAMP = ["#c9c8c2", "#a3a29c", "#7c7b76", "#52514e", "#2e2d2b", "#0b0b0b"]  # n, light to dark


def _style(ax, title, ylabel, threshold, log=False, xlabel=True, threshold_label=True):
    ax.set_facecolor(SURFACE)
    ax.set_title(title, loc="left", fontsize=10, color=INK, pad=6)
    if xlabel:
        ax.set_xlabel("clauses per variable (m / n)", color=INK_2, fontsize=8)
    if ylabel:
        ax.set_ylabel(ylabel, color=INK_2, fontsize=8)
    if log:
        ax.set_yscale("log")
    ax.grid(True, color=GRID, linewidth=0.8)
    ax.set_axisbelow(True)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    for side in ("left", "bottom"):
        ax.spines[side].set_color(GRID)
    ax.tick_params(colors=INK_2, labelsize=7)
    if threshold:
        ax.axvline(threshold, color=INK_2, linewidth=1, linestyle=(0, (4, 3)))
        if threshold_label:
            ax.annotate(f"threshold {threshold:g}", xy=(threshold, 0),
                        xycoords=("data", "axes fraction"), xytext=(4, 4),
                        textcoords="offset points", va="bottom", fontsize=7, color=INK_2)


def _line(ax, pts, color, label, log):
    pts = [(x, y) for x, y in pts if y is not None and (y > 0 or not log)]
    if not pts:
        return False
    xs, ys = zip(*sorted(pts))
    ax.plot(xs, ys, color=color, linewidth=2, marker="o", markersize=4,
            markeredgecolor=SURFACE, markeredgewidth=1.2, label=label)
    return True


def _legend(fig, labels, colors):
    from matplotlib.lines import Line2D
    handles = [Line2D([], [], color=colors[s], linewidth=2, marker="o", markersize=5,
                      markeredgecolor=SURFACE, markeredgewidth=1.5) for s in labels]
    top = 1 - 0.42 / fig.get_size_inches()[1]
    fig.legend(handles, labels, loc="upper left", bbox_to_anchor=(0.005, top),
               ncol=min(len(labels), 4), frameon=False, fontsize=9, labelcolor=INK_2)


def _grid(plt, nrows, ncols, title, panel_w=4.0, panel_h=3.1):
    fig, axes = plt.subplots(nrows, ncols, figsize=(max(panel_w * ncols, 6.5), panel_h * nrows + 0.9),
                             facecolor=SURFACE, squeeze=False)
    # fig.text, not suptitle: tight_layout reserves extra room for a suptitle
    fig.text(0.01, 1 - 0.12 / fig.get_size_inches()[1], title, ha="left", va="top",
             fontsize=13, color=INK)
    return fig, axes


def _finish(fig, path, header_in=0.62):
    """Lay out the panels below a fixed-height header (title + legend)."""
    height = fig.get_size_inches()[1]
    fig.tight_layout(rect=(0, 0, 1, 1 - header_in / height))
    fig.savefig(path, dpi=150, facecolor=SURFACE)


def _share_y(axes_row):
    """Give the panels of one k the same y range, so the n's can be compared."""
    used = [ax for ax in axes_row if ax.has_data()]
    if len(used) < 2:
        return
    lo = min(ax.get_ylim()[0] for ax in used)
    hi = max(ax.get_ylim()[1] for ax in used)
    for ax in used:
        ax.set_ylim(lo, hi)


def plot_all(rows, summary, phase, solvers, thresholds, out_dir, paths=None):
    try:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
    except ImportError:
        print("matplotlib not installed; skipping plots (python3 -m pip install matplotlib)")
        return []

    if len(solvers) > len(SERIES):
        print(f"plotting the first {len(SERIES)} loggers only ({len(solvers)} in the run)")
        solvers = solvers[:len(SERIES)]
    colors = {s: SERIES[i] for i, s in enumerate(solvers)}
    ks = sorted({s["k"] for s in summary})
    ns = {k: sorted({s["n"] for s in summary if s["k"] == k}) for k in ks}
    ncols = max(len(v) for v in ns.values())
    plot_dir = Path(out_dir) / "plots"
    plot_dir.mkdir(exist_ok=True)
    written = []

    def save(fig, name):
        path = plot_dir / f"{name}.png"
        _finish(fig, path)
        plt.close(fig)
        written.append(path)

    def series(key, k, n, solver):
        return [(r["ratio"], r[key]) for r in summary
                if r["solver"] == solver and r["k"] == k and r["n"] == n]

    # 1. every metric: rows = k, columns = n
    for name, (_, title, unit, pool, log) in METRICS.items():
        key = f"median_{name}"
        if not any(r[key] for r in summary):
            continue  # not measured in this run (no --verify, or Python loggers only)
        if name == "skipped_resolution":
            # a real 0 is worth seeing here; failed paths' placeholder 0 isn't
            paths = paths or {}
            shown = [s for s in solvers
                     if "resolution" in s or "resolution" in paths.get(s, "")]
        else:
            shown = [s for s in solvers if any(r[key] for r in summary if r["solver"] == s)]
        if not shown:
            continue
        what = "SAT and UNSAT" if pool == "finished" else "UNSAT"
        fig, axes = _grid(plt, len(ks), ncols, f"{title}: median per ratio ({what})")
        for i, k in enumerate(ks):
            for j in range(ncols):
                ax = axes[i][j]
                if j >= len(ns[k]):
                    ax.set_visible(False)
                    continue
                n = ns[k][j]
                _style(ax, f"k = {k}, n = {n}",
                       f"{unit}{' (log)' if log else ''}" if j == 0 else None,
                       thresholds.get(k), log, xlabel=(i == len(ks) - 1),
                       threshold_label=(j == 0))
                drawn = [_line(ax, series(key, k, n, s), colors[s], s, log) for s in shown]
                if not any(drawn):
                    ax.annotate("no finished runs", xy=(0.5, 0.5), xycoords="axes fraction",
                                ha="center", va="center", fontsize=9, color=INK_2)
                if not log:
                    ax.set_ylim(-0.03, 1.03)
            if log:
                _share_y(axes[i][:len(ns[k])])
        _legend(fig, shown, colors)
        save(fig, name)

    # 2. phase transition: one panel per k, one line per n
    fig, axes = _grid(plt, 1, len(ks), "P(UNSAT) by clause/variable ratio (property of the formulas)")
    for j, k in enumerate(ks):
        ax = axes[0][j]
        _style(ax, f"k = {k}", "fraction UNSAT" if j == 0 else None, thresholds.get(k))
        shades = RAMP[-len(ns[k]):] if len(ns[k]) > 1 else [INK_2]
        for n, shade in zip(ns[k][-len(RAMP):], shades):
            _line(ax, [(p["ratio"], p["p_unsat"]) for p in phase if p["k"] == k and p["n"] == n],
                  shade, f"n = {n}", False)
        ax.set_ylim(-0.03, 1.03)
        ax.legend(frameon=False, fontsize=8, labelcolor=INK_2)
    save(fig, "phase_transition")

    # 3. cactus: formulas solved within t seconds, one panel per k
    fig, axes = _grid(plt, 1, len(ks), "Formulas solved within a time limit")
    for j, k in enumerate(ks):
        ax = axes[0][j]
        _style(ax, f"k = {k}", "solve time (s, log)" if j == 0 else None, None, True, xlabel=False)
        ax.set_xlabel("formulas solved", color=INK_2, fontsize=8)
        for s in solvers:
            ts = sorted(r["time_s"] for r in rows if r["solver"] == s and r["k"] == k
                        and r["status"] in ("SAT", "UNSAT") and r["time_s"])
            if ts:
                ax.plot(range(1, len(ts) + 1), ts, color=colors[s], linewidth=2, label=s)
    _legend(fig, solvers, colors)
    save(fig, "cactus")

    # 4. overview: headline metrics (rows) at the largest n of each k (columns)
    headline = [m for m in ("solve_time", "tree_nodes", "lemmas_logged", "core_lemmas",
                            "removed_share") if any(r[f"median_{m}"] for r in summary)]
    fig, axes = _grid(plt, len(headline), len(ks), "Overview: largest n of each k")
    for i, name in enumerate(headline):
        _, title, unit, _, log = METRICS[name]
        for j, k in enumerate(ks):
            ax = axes[i][j]
            n = ns[k][-1]
            _style(ax, f"k = {k}, n = {n}" if i == 0 else "",
                   f"{title.split(' (')[0].lower()}{' (log)' if log else ''}" if j == 0 else None,
                   thresholds.get(k), log, xlabel=(i == len(headline) - 1),
                   threshold_label=(i == 0 and j == 0))
            for s in solvers:
                _line(ax, series(f"median_{name}", k, n, s), colors[s], s, log)
            if not log:
                ax.set_ylim(-0.03, 1.03)
    _legend(fig, solvers, colors)
    save(fig, "overview")
    return written


# --------------------------------------------------------------------------

def main():
    p = argparse.ArgumentParser(description="Measure and plot a benchmark run.",
                                formatter_class=argparse.ArgumentDefaultsHelpFormatter)
    p.add_argument("run_dir", help="folder written by random-k-sat.py")
    p.add_argument("--verify", action="store_true", help="check every proof with drat-trim")
    p.add_argument("--solvers", nargs="+", default=None,
                   help="only analyse these loggers (labels as in results.csv)")
    p.add_argument("--jobs", type=int, default=os.cpu_count() or 4,
                   help="parallel drat-trim checks")
    p.add_argument("--check-timeout", type=float, default=60, help="seconds per drat-trim check")
    p.add_argument("--no-plots", action="store_true")
    args = p.parse_args()

    run_dir = Path(args.run_dir)
    rows, info = load_run(run_dir)
    if not rows:
        sys.exit("results.csv is empty")
    solvers = [s["label"] for s in info["solvers"]]
    if args.solvers:
        unknown = set(args.solvers) - set(solvers)
        if unknown:
            sys.exit(f"not in this run: {sorted(unknown)}; run has {solvers}")
        solvers = [s for s in solvers if s in args.solvers]
        rows = [r for r in rows if r["solver"] in solvers]

    drat_trim = None
    if args.verify:
        drat_trim = find_drat_trim()
        if not drat_trim or not Path(drat_trim).exists():
            sys.exit("drat-trim not found: build it with 'make' at the repo root "
                     "or set DRAT_TRIM=/path/to/drat-trim")
        print(f"checking proofs with {drat_trim} ...")

    # A subset gets its own folder so it never overwrites the full analysis.
    out_dir = run_dir
    if args.solvers:
        out_dir = run_dir / "subsets" / "+".join(s.replace("/", "_") for s in solvers)
        out_dir.mkdir(parents=True, exist_ok=True)

    measure(run_dir, rows, args.verify, drat_trim, args.jobs, args.check_timeout)
    summary = sorted(summarize(rows),
                     key=lambda s: (solvers.index(s["solver"]), s["k"], s["n"], s["m"]))
    phase = phase_transition(rows)

    write_csv(out_dir / "metrics.csv", rows)
    write_csv(out_dir / "summary.csv", summary)

    print_overall(overall(rows, solvers))
    if args.verify:
        checked = [r for r in rows if "verdict" in r]
        bad = [r for r in checked if r["verdict"] == "FAILED"]
        slow = sum(r["verdict"] == "TIMEOUT" for r in checked)
        missing = [r for r in rows if r["status"] == "UNSAT" and r.get("logged_lemmas") is None]
        print(f"\ndrat-trim: {sum(r['verdict'] == 'VERIFIED' for r in checked)} verified, "
              f"{len(bad)} not verified, {slow} ran out of checking time")
        for r in bad[:10]:
            print(f"  {r['solver']} {r['id']}")
        if missing:
            print(f"  {len(missing)} UNSAT answers had no proof file")

    if not args.no_plots:
        paths = {s["label"]: s.get("path", "") for s in info["solvers"]}
        for path in plot_all(rows, summary, phase, solvers, info["thresholds"], out_dir, paths):
            print(f"plot: {path}")
    print(f"metrics: {out_dir / 'metrics.csv'}\nsummary: {out_dir / 'summary.csv'}")


if __name__ == "__main__":
    main()
