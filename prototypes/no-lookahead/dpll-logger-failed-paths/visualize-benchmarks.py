#!/usr/bin/env python3
"""
Measure and plot the results of a random-k-sat.py run.

    python visualize-benchmarks.py benchmarks/<run>            # metrics + plots
    python visualize-benchmarks.py benchmarks/<run> --verify   # also run drat-trim

Reads   <run>/results.csv, <run>/cnf/, <run>/raw_proofs/
Writes  <run>/metrics.csv    one row per instance, with proof statistics
                             (and drat-trim results with --verify)
        <run>/summary.csv    one row per (n, m): medians and rates
        <run>/plots/*.png    phase transition, solve time, proof size, ...

The measurement functions (proof_stats, drat_trim_check, summarize) are plain
functions, so you can also import them in a notebook:

    import importlib.util, sys
    spec = importlib.util.spec_from_file_location("vb", "visualize-benchmarks.py")
    vb = importlib.util.module_from_spec(spec); spec.loader.exec_module(vb)
    vb.proof_stats("benchmarks/<run>/raw_proofs/<id>.drat")
"""

import argparse
import csv
import os
import re
import statistics
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
THRESHOLDS = {2: 1.0, 3: 4.267, 4: 9.931, 5: 21.117, 6: 43.37, 7: 87.79}


# --------------------------------------------------------------------------
# Loading
# --------------------------------------------------------------------------

def _num(x):
    if x in ("", None):
        return None
    try:
        return int(x)
    except ValueError:
        return float(x)


def load_results(run_dir):
    """results.csv as a list of dicts with numeric fields converted."""
    with open(Path(run_dir) / "results.csv") as f:
        rows = list(csv.DictReader(f))
    for r in rows:
        for key in ("k", "n", "m", "ratio", "distance", "seed", "time_s",
                    "failed_nodes", "proof_lemmas", "proof_literals"):
            r[key] = _num(r.get(key))
    return rows


# --------------------------------------------------------------------------
# Proof measurements
# --------------------------------------------------------------------------

def proof_stats(proof_path):
    """Size statistics of a DRAT proof file (deletion lines are counted apart).

    lemmas         number of added clauses (including the final empty clause)
    literals       total literals over all added clauses
    mean_len       average lemma length
    max_len        longest lemma
    units          lemmas of length 1
    deletions      number of 'd' lines
    bytes          file size
    """
    lengths, deletions = [], 0
    with open(proof_path) as f:
        for line in f:
            if line.startswith("d"):
                deletions += 1
                continue
            if line.strip():
                lengths.append(len(line.split()) - 1)
    return {
        "lemmas": len(lengths),
        "literals": sum(lengths),
        "mean_len": round(statistics.fmean(lengths), 3) if lengths else 0,
        "max_len": max(lengths, default=0),
        "units": sum(1 for x in lengths if x == 1),
        "deletions": deletions,
        "bytes": os.path.getsize(proof_path),
    }


def find_drat_trim():
    """DRAT_TRIM env var, else <repo root>/bin/drat-trim, else drat-trim on PATH."""
    if os.environ.get("DRAT_TRIM"):
        return os.environ["DRAT_TRIM"]
    try:
        root = subprocess.run(["git", "-C", str(HERE), "rev-parse", "--show-toplevel"],
                              capture_output=True, text=True, check=True).stdout.strip()
        candidate = Path(root) / "bin" / "drat-trim"
        if candidate.exists():
            return str(candidate)
    except (subprocess.CalledProcessError, FileNotFoundError):
        pass
    from shutil import which
    return which("drat-trim")


_LEMMAS_RE = re.compile(r"^c (\d+) of (\d+) lemmas in core")
_CLAUSES_RE = re.compile(r"^c (\d+) of (\d+) clauses in core")


def drat_trim_check(cnf_path, proof_path, drat_trim, timeout=60):
    """Check one proof with drat-trim and return what it reports.

    verified       True only if exit code is 0 AND the verdict is 's VERIFIED'
    verdict        the 's ...' line, or CRASH / TIMEOUT
    check_s        wall-clock checking time
    core_lemmas    lemmas drat-trim needed (size of the trimmed proof)
    core_clauses   original clauses used (size of the unsat core)
    """
    start = time.perf_counter()
    try:
        proc = subprocess.run([drat_trim, str(cnf_path), str(proof_path), "-t", str(timeout)],
                              capture_output=True, timeout=timeout + 5)
        out = proc.stdout.decode(errors="replace").replace("\r", "")
        code = proc.returncode
    except subprocess.TimeoutExpired:
        return {"verified": False, "verdict": "TIMEOUT", "check_s": timeout,
                "core_lemmas": None, "core_clauses": None}
    elapsed = time.perf_counter() - start

    verdict = next((l for l in out.splitlines() if l.startswith("s ")), None)
    if verdict is None:
        verdict = f"CRASH (exit {code})"   # drat-trim can segfault on bad proofs
    core_lemmas = core_clauses = None
    for line in out.splitlines():
        if (mt := _LEMMAS_RE.match(line)):
            core_lemmas = int(mt.group(1))
        elif (mt := _CLAUSES_RE.match(line)):
            core_clauses = int(mt.group(1))
    return {"verified": code == 0 and verdict == "s VERIFIED", "verdict": verdict,
            "check_s": round(elapsed, 4), "core_lemmas": core_lemmas,
            "core_clauses": core_clauses}


def measure(run_dir, rows, verify=False, drat_trim=None, jobs=4, timeout=60):
    """Add proof statistics (and drat-trim results) to every UNSAT row."""
    run_dir = Path(run_dir)
    unsat = [r for r in rows if r["status"] == "UNSAT"]

    for r in unsat:
        for key, value in proof_stats(run_dir / "raw_proofs" / f"{r['id']}.drat").items():
            r[f"proof_{key}"] = value

    if verify:
        def check(r):
            return r, drat_trim_check(run_dir / "cnf" / f"{r['id']}.cnf",
                                      run_dir / "raw_proofs" / f"{r['id']}.drat",
                                      drat_trim, timeout)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for r, res in pool.map(check, unsat):
                r.update({f"drat_{k}": v for k, v in res.items()})
                if res["core_lemmas"] is not None and r["proof_lemmas"]:
                    r["drat_kept_frac"] = round(res["core_lemmas"] / r["proof_lemmas"], 4)
    return rows


# --------------------------------------------------------------------------
# Aggregation
# --------------------------------------------------------------------------

def _median(xs):
    xs = [x for x in xs if x is not None]
    return statistics.median(xs) if xs else None


def summarize(rows):
    """One row per (n, m): rates and medians across that batch of formulas."""
    groups = {}
    for r in rows:
        groups.setdefault((r["n"], r["m"]), []).append(r)
    out = []
    for (n, m), rs in sorted(groups.items()):
        solved = [r for r in rs if r["status"] in ("SAT", "UNSAT")]
        unsat = [r for r in rs if r["status"] == "UNSAT"]
        checked = [r for r in unsat if "drat_verified" in r]
        out.append({
            "k": rs[0]["k"], "n": n, "m": m, "ratio": round(m / n, 4),
            "distance": rs[0]["distance"], "count": len(rs),
            "sat": sum(r["status"] == "SAT" for r in rs),
            "unsat": len(unsat),
            "timeout": sum(r["status"] == "TIMEOUT" for r in rs),
            "error": sum(r["status"] == "ERROR" for r in rs),
            # P(UNSAT) among instances that finished; None if none finished
            "p_unsat": round(len(unsat) / len(solved), 4) if solved else None,
            "median_time_s": _median([r["time_s"] for r in solved]),
            "median_failed_nodes": _median([r["failed_nodes"] for r in solved]),
            "median_proof_lemmas": _median([r.get("proof_lemmas") for r in unsat]),
            "median_proof_literals": _median([r.get("proof_literals") for r in unsat]),
            "median_lemma_len": _median([r.get("proof_mean_len") for r in unsat]),
            "verified": sum(bool(r.get("drat_verified")) for r in checked) if checked else None,
            "checked": len(checked) if checked else None,
            "median_kept_frac": _median([r.get("drat_kept_frac") for r in checked]),
            "median_check_s": _median([r.get("drat_check_s") for r in checked]),
        })
    return out


def write_csv(path, rows):
    fields = []
    for r in rows:
        fields += [k for k in r if k not in fields]
    with open(path, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        w.writerows(rows)


def print_summary(summary):
    print(f"{'n':>4} {'m':>5} {'ratio':>6}  {'SAT':>4} {'UNSAT':>5} {'T/O':>4}  "
          f"{'med time':>9} {'med lemmas':>10} {'med lits':>9}  {'verified':>9} {'kept':>5}")
    for s in summary:
        t = "-" if s["median_time_s"] is None else f"{s['median_time_s']:.3f}"
        lem = "-" if s["median_proof_lemmas"] is None else f"{s['median_proof_lemmas']:g}"
        lit = "-" if s["median_proof_literals"] is None else f"{s['median_proof_literals']:g}"
        ver = "-" if s["checked"] is None else f"{s['verified']}/{s['checked']}"
        kept = "-" if s["median_kept_frac"] is None else f"{s['median_kept_frac']:.0%}"
        print(f"{s['n']:4d} {s['m']:5d} {s['ratio']:6.2f}  {s['sat']:4d} {s['unsat']:5d} "
              f"{s['timeout']:4d}  {t:>9} {lem:>10} {lit:>9}  {ver:>9} {kept:>5}")


# --------------------------------------------------------------------------
# Plots
# --------------------------------------------------------------------------

# Categorical colors in fixed order (one per n); text and grid stay neutral.
SERIES = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100",
          "#e87ba4", "#008300", "#6250d6", "#e34948"]
SURFACE, INK, INK_2, GRID = "#fcfcfb", "#0b0b0b", "#52514e", "#e4e3df"


def _style(ax, title, ylabel, threshold, log=False):
    ax.set_facecolor(SURFACE)
    ax.set_title(title, loc="left", fontsize=12, color=INK, pad=10)
    ax.set_xlabel("clauses per variable (m / n)", color=INK_2)
    ax.set_ylabel(ylabel, color=INK_2)
    if log:
        ax.set_yscale("log")
    ax.grid(True, color=GRID, linewidth=0.8)
    ax.set_axisbelow(True)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    for side in ("left", "bottom"):
        ax.spines[side].set_color(GRID)
    ax.tick_params(colors=INK_2, labelsize=9)
    if threshold:
        ax.axvline(threshold, color=INK_2, linewidth=1, linestyle=(0, (4, 3)))
        ax.annotate(f"threshold {threshold:g}", xy=(threshold, 0), xycoords=("data", "axes fraction"),
                    xytext=(4, 4), textcoords="offset points", va="bottom",
                    fontsize=8, color=INK_2)


def _series_plot(ax, summary, key, ns, label_ends=True):
    """One line per n; skip ratios where the metric is undefined.

    Bounded 0-1 charts pass label_ends=False: their lines often end at the same
    value, so the legend identifies them instead of stacked end labels.
    """
    ends = []
    for i, n in enumerate(ns):
        pts = [(s["ratio"], s[key]) for s in summary if s["n"] == n and s[key] is not None]
        if ax.get_yscale() == "log":  # 0 (e.g. no backtracking at all) has no log position
            pts = [(x, y) for x, y in pts if y > 0]
        if not pts:
            continue
        xs, ys = zip(*sorted(pts))
        ax.plot(xs, ys, color=SERIES[i], linewidth=2, marker="o", markersize=5,
                markeredgecolor=SURFACE, markeredgewidth=1.5, label=f"n = {n}")
        ends.append((xs[-1], ys[-1], n))
    if label_ends and len(ns) <= 4:
        _direct_labels(ax, ends)


def _direct_labels(ax, ends, min_gap=11):
    """Label each line at its right end, pushing labels apart so none overlap."""
    if not ends:
        return
    fig = ax.figure
    fig.canvas.draw()  # finalise limits and scales before converting coordinates
    pts = sorted((ax.transData.transform((x, y))[1], x, y, n) for x, y, n in ends)
    placed = []
    for y_px, x, y, n in pts:  # bottom to top, each at least min_gap px above the last
        target = y_px if not placed else max(y_px, placed[-1] + min_gap * fig.dpi / 72)
        placed.append(target)
        dy_pt = (target - y_px) * 72 / fig.dpi
        ax.annotate(f"n={n}", xy=(x, y), xytext=(6, dy_pt), textcoords="offset points",
                    va="center", fontsize=8, color=INK_2)


def plot_all(summary, run_dir, k):
    try:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
    except ImportError:
        print("matplotlib not installed; skipping plots (pip install matplotlib)")
        return []

    ns = sorted({s["n"] for s in summary})
    if len(ns) > len(SERIES):
        print(f"plotting the first {len(SERIES)} values of n only ({len(ns)} present)")
        ns = ns[:len(SERIES)]
    threshold = THRESHOLDS.get(k)
    plot_dir = Path(run_dir) / "plots"
    plot_dir.mkdir(exist_ok=True)

    charts = [
        ("phase_transition", "P(UNSAT) among solved formulas", "fraction UNSAT", "p_unsat", False),
        ("solve_time", "Median solve time", "seconds (log)", "median_time_s", True),
        ("search_effort", "Median failed search nodes (SAT and UNSAT)", "failed nodes (log)",
         "median_failed_nodes", True),
        ("proof_lemmas", "Median raw proof length (UNSAT only)", "lemmas (log)",
         "median_proof_lemmas", True),
        ("proof_literals", "Median raw proof size (UNSAT only)", "literals (log)",
         "median_proof_literals", True),
    ]
    if any(s["median_kept_frac"] is not None for s in summary):
        charts.append(("drat_kept", "Share of lemmas drat-trim kept (UNSAT only)",
                       "kept / raw lemmas", "median_kept_frac", False))

    written = []
    for name, title, ylabel, key, log in charts:
        if not any(s[key] for s in summary if s["n"] in ns):
            continue
        fig, ax = plt.subplots(figsize=(7.5, 4.5), facecolor=SURFACE)
        _style(ax, title, ylabel, threshold, log)
        if key in ("p_unsat", "median_kept_frac"):
            ax.set_ylim(-0.03, 1.03)
        _series_plot(ax, summary, key, ns, label_ends=key not in ("p_unsat", "median_kept_frac"))
        if len(ns) > 1:
            ax.legend(frameon=False, fontsize=9, labelcolor=INK_2, loc="best")
        fig.tight_layout()
        path = plot_dir / f"{name}.png"
        fig.savefig(path, dpi=150, facecolor=SURFACE)
        plt.close(fig)
        written.append(path)

    # Overview: small multiples of the four headline charts, one y-axis each.
    grid = [c for c in charts if c[0] in ("phase_transition", "solve_time",
                                          "proof_lemmas", "search_effort")]
    fig, axes = plt.subplots(2, 2, figsize=(12, 8), facecolor=SURFACE)
    for ax, (name, title, ylabel, key, log) in zip(axes.flat, grid):
        _style(ax, title, ylabel, threshold, log)
        if key == "p_unsat":
            ax.set_ylim(-0.03, 1.03)
        _series_plot(ax, summary, key, ns, label_ends=key not in ("p_unsat", "median_kept_frac"))
    if len(ns) > 1:
        handles, labels = axes.flat[0].get_legend_handles_labels()
        fig.legend(handles, labels, loc="upper center", ncol=len(ns), frameon=False,
                   fontsize=10, labelcolor=INK_2)
        fig.tight_layout(rect=(0, 0, 1, 0.95))
    else:
        fig.tight_layout()
    path = plot_dir / "overview.png"
    fig.savefig(path, dpi=150, facecolor=SURFACE)
    plt.close(fig)
    written.append(path)
    return written


# --------------------------------------------------------------------------

def main():
    p = argparse.ArgumentParser(description="Measure and plot a random-k-sat.py run.",
                                formatter_class=argparse.ArgumentDefaultsHelpFormatter)
    p.add_argument("run_dir", help="folder written by random-k-sat.py")
    p.add_argument("--verify", action="store_true", help="check every proof with drat-trim")
    p.add_argument("--jobs", type=int, default=os.cpu_count() or 4,
                   help="parallel drat-trim checks")
    p.add_argument("--check-timeout", type=float, default=60, help="seconds per drat-trim check")
    p.add_argument("--no-plots", action="store_true")
    args = p.parse_args()

    run_dir = Path(args.run_dir)
    rows = load_results(run_dir)
    if not rows:
        sys.exit("results.csv is empty")

    drat_trim = None
    if args.verify:
        drat_trim = find_drat_trim()
        if not drat_trim or not Path(drat_trim).exists():
            sys.exit("drat-trim not found: build it with 'make' at the repo root "
                     "or set DRAT_TRIM=/path/to/drat-trim")
        print(f"checking proofs with {drat_trim} ...")

    measure(run_dir, rows, args.verify, drat_trim, args.jobs, args.check_timeout)
    summary = summarize(rows)
    write_csv(run_dir / "metrics.csv", rows)
    write_csv(run_dir / "summary.csv", summary)
    print_summary(summary)

    if args.verify:
        failed = [r for r in rows if r["status"] == "UNSAT" and not r.get("drat_verified")]
        print(f"\ndrat-trim: {sum(1 for r in rows if r.get('drat_verified'))} verified, "
              f"{len(failed)} not verified")
        for r in failed[:10]:
            print(f"  {r['id']}: {r.get('drat_verdict')}")

    if not args.no_plots:
        for path in plot_all(summary, run_dir, rows[0]["k"]):
            print(f"plot: {path}")
    print(f"metrics: {run_dir / 'metrics.csv'}\nsummary: {run_dir / 'summary.csv'}")


if __name__ == "__main__":
    main()