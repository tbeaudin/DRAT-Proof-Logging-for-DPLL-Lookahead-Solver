#!/usr/bin/env python3
"""
Measure, compare and plot the C DPLL loggers in a random-k-sat.py run. Modelled on
benchmark/visualize-benchmarks.py, with the size of the search tree alongside the proofs.

    python performant/benchmark/visualize-benchmarks.py <run>                     # metrics + plots
    python performant/benchmark/visualize-benchmarks.py <run> --verify            # + drat-trim
    python performant/benchmark/visualize-benchmarks.py <run> --baseline failed-paths-up

Reads   <run>/results.csv, <run>/run.json, <run>/cnf/, <run>/proofs/<logger>/
Writes  <run>/metrics.csv      one row per (formula, logger) with proof statistics
                               (and drat-trim results with --verify)
        <run>/summary.csv      one row per (logger, n, m): medians and rates
        <run>/comparison.csv   one row per (logger, n, m): each logger relative to
                               the baseline on the formulas both proved UNSAT
        <run>/plots/*.png      see PLOTS below
        With --solvers A B, the same files go in <run>/subsets/A+B/ instead.

Comparisons are paired: a logger's proof for a formula is divided by the
baseline's proof for the same formula, and the ratios are averaged
geometrically. Below 1 means smaller proofs than the baseline. The baseline is
the first logger in the run unless --baseline is given.

PLOTS (one panel per n, one line per logger, same color per logger everywhere)
    phase_transition   P(UNSAT) by ratio (a property of the formulas)
    solve_time         median solve time
    tree_size          median DPLL tree size in nodes, SAT and UNSAT
    lemmas_per_branch  median lemmas logged per branching node (UNSAT)
    tree_vs_lemmas     lemmas against branching nodes, one dot per formula, with a line
                       for one lemma per branch
    failed_literals    median failed literals found, SAT and UNSAT     (where probing is used)
    search_effort      median lemmas logged, SAT and UNSAT
    proof_lemmas       median raw proof length
    proof_literals     median raw proof size in literals
    skipped_resolution median share of inner nodes that reused a child's proof node
    core_lemmas        median trimmed proof length (drat-trim core)    --verify
    kept_share         share of each raw proof drat-trim kept          --verify
    relative_*         geometric mean ratio to the baseline            2+ loggers
    scatter_*          proof length per formula, logger vs baseline    2+ loggers
    cactus             formulas solved within a given time
    overview           the headline charts in one figure

The measurement functions are plain functions; to use them in a notebook:

    import importlib.util
    spec = importlib.util.spec_from_file_location("vb", "performant/benchmark/visualize-benchmarks.py")
    vb = importlib.util.module_from_spec(spec); spec.loader.exec_module(vb)
    vb.proof_stats("<run>/proofs/failed-paths/<id>.drat")
"""

import argparse
import csv
import json
import math
import os
import re
import statistics
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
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
        for key in ("k", "n", "m", "ratio", "distance", "step", "seed", "time_s", "wall_s",
                    "logged_lemmas", "proof_lemmas", "proof_literals", "skipped_resolution_rate",
                    "tree_nodes", "tree_inner_nodes", "tree_leaves", "lemmas_per_branch",
                    "lemmas_per_node", "failed_literals", "probes", "propagations"):
            r[key] = _num(r.get(key))
    info_path = run_dir / "run.json"
    info = json.loads(info_path.read_text()) if info_path.exists() else {}
    if "solvers" not in info:  # order of first appearance
        info["solvers"] = [{"label": l} for l in dict.fromkeys(r["solver"] for r in rows)]
    return rows, info


# --------------------------------------------------------------------------
# Proof measurements
# --------------------------------------------------------------------------

PROOF_STATS_MAX_BYTES = 256 << 20   # reading a proof in Python gets slow past this


def proof_stats(proof_path):
    """Size statistics of a DRAT proof file (deletion lines are counted apart).

    lemmas      added clauses, including the final empty clause
    literals    total literals over all added clauses
    mean_len    average lemma length;  max_len  longest lemma
    units       lemmas of length 1;    deletions  number of 'd' lines
    bytes       file size
    """
    size = os.path.getsize(proof_path)
    if size > PROOF_STATS_MAX_BYTES:   # the solver already reported the totals
        return {"bytes": size}
    lengths, deletions = [], 0
    with open(proof_path) as f:
        for line in f:
            if line.startswith("d"):
                deletions += 1
            elif line.strip():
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
    """DRAT_TRIM env var, else <repo>/bin/drat-trim, else drat-trim on PATH."""
    if os.environ.get("DRAT_TRIM"):
        return os.environ["DRAT_TRIM"]
    candidate = REPO / "bin" / "drat-trim"
    if candidate.exists():
        return str(candidate)
    from shutil import which
    return which("drat-trim")


_LEMMAS_RE = re.compile(r"^c (\d+) of (\d+) lemmas in core")
_CLAUSES_RE = re.compile(r"^c (\d+) of (\d+) clauses in core")


def drat_trim_check(cnf_path, proof_path, drat_trim, timeout=60):
    """Check one proof with drat-trim.

    verified      True only if exit code is 0 AND the verdict is 's VERIFIED'
    verdict       the 's ...' line, or CRASH (exit N) / TIMEOUT
    timed_out     True if drat-trim ran out of time: no judgement on the proof
    check_s       wall-clock checking time
    core_lemmas   lemmas drat-trim needed (= trimmed proof length)
    core_clauses  original clauses it used (= unsat core size)
    """
    start = time.perf_counter()
    try:
        proc = subprocess.run([drat_trim, str(cnf_path), str(proof_path), "-t", str(int(timeout))],
                              capture_output=True, timeout=timeout + 5)
    except subprocess.TimeoutExpired:
        return {"verified": False, "timed_out": True, "verdict": "TIMEOUT", "check_s": timeout,
                "core_lemmas": None, "core_clauses": None}
    elapsed = time.perf_counter() - start
    out = proc.stdout.decode(errors="replace").replace("\r", "")
    verdict = next((l for l in out.splitlines() if l.startswith("s ")), None) \
        or f"CRASH (exit {proc.returncode})"  # drat-trim can segfault on bad proofs
    core_lemmas = core_clauses = None
    for line in out.splitlines():
        if (mt := _LEMMAS_RE.match(line)):
            core_lemmas = int(mt.group(1))
        elif (mt := _CLAUSES_RE.match(line)):
            core_clauses = int(mt.group(1))
    # drat-trim exits with 1 after "c trivial UNSAT", when the input has an empty clause.
    verified = verdict == "s VERIFIED" and (proc.returncode == 0 or "c trivial UNSAT" in out)
    return {"verified": verified, "timed_out": verdict == "s TIMEOUT", "verdict": verdict,
            "check_s": round(elapsed, 4), "core_lemmas": core_lemmas,
            "core_clauses": core_clauses}


def proof_path(run_dir, row):
    return Path(run_dir) / "proofs" / row["solver"] / f"{row['id']}.drat"


def measure(run_dir, rows, verify=False, drat_trim=None, jobs=4, timeout=60):
    """Add proof statistics (and drat-trim results) to every UNSAT row with a proof."""
    unsat = [r for r in rows if r["status"] == "UNSAT" and proof_path(run_dir, r).exists()]
    for r in unsat:
        for key, value in proof_stats(proof_path(run_dir, r)).items():
            r[f"proof_{key}"] = value
    if verify:
        def check(r):
            return r, drat_trim_check(Path(run_dir) / "cnf" / f"{r['id']}.cnf",
                                      proof_path(run_dir, r), drat_trim, timeout)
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


def _geomean(xs):
    xs = [x for x in xs if x is not None and x > 0]
    # Significant digits, not decimal places: ratios here can be far below 0.0001.
    return float(f"{math.exp(statistics.fmean(math.log(x) for x in xs)):.4g}") if xs else None


METRICS = {  # summary column -> row field it is the median of
    "median_time_s": "time_s",
    "median_logged_lemmas": "logged_lemmas",
    "median_tree_nodes": "tree_nodes",
    "median_tree_inner_nodes": "tree_inner_nodes",
    "median_failed_literals": "failed_literals",
    "median_lemmas_per_branch": "lemmas_per_branch",
    "median_lemmas_per_node": "lemmas_per_node",
    "median_proof_lemmas": "proof_lemmas",
    "median_proof_literals": "proof_literals",
    "median_skipped_resolution_rate": "skipped_resolution_rate",
    "median_core_lemmas": "drat_core_lemmas",
    "median_kept_frac": "drat_kept_frac",
    "median_check_s": "drat_check_s",
}


# Over SAT and UNSAT. The lemmas-per-branch ratios are UNSAT only: a SAT run stops part way through
# a tree, and resolution refutation writes nothing for it.
FINISHED_METRICS = {"time_s", "logged_lemmas", "skipped_resolution_rate", "tree_nodes",
                    "tree_inner_nodes", "failed_literals"}


def summarize(rows):
    """One row per (solver, n, m): counts, rates and medians."""
    groups = {}
    for r in rows:
        groups.setdefault((r["solver"], r["n"], r["m"]), []).append(r)
    out = []
    for (solver, n, m), rs in groups.items():
        finished = [r for r in rs if r["status"] in ("SAT", "UNSAT")]
        unsat = [r for r in rs if r["status"] == "UNSAT"]
        checked = [r for r in unsat if "drat_verified" in r]
        s = {"solver": solver, "k": rs[0]["k"], "n": n, "m": m, "ratio": round(m / n, 4),
             "count": len(rs), "sat": sum(r["status"] == "SAT" for r in rs),
             "unsat": len(unsat), "timeout": sum(r["status"] == "TIMEOUT" for r in rs),
             "proof_limit": sum(r["status"] == "PROOF_LIMIT" for r in rs),
             "error": sum(r["status"] == "ERROR" for r in rs)}
        for col, field in METRICS.items():
            pool = finished if field in FINISHED_METRICS else unsat
            s[col] = _median([r.get(field) for r in pool])
        s["verified"] = sum(bool(r.get("drat_verified")) for r in checked) if checked else None
        s["checked"] = len(checked) if checked else None
        out.append(s)
    return out


def phase_transition(rows):
    """P(UNSAT) per (n, m), from every formula some logger finished.
    (Loggers that disagree are reported by random-k-sat.py; any UNSAT wins here.)"""
    by_formula = {}
    for r in rows:
        if r["status"] in ("SAT", "UNSAT"):
            key = (r["n"], r["m"], r["id"])
            by_formula[key] = by_formula.get(key) == "UNSAT" or r["status"] == "UNSAT"
    groups = {}
    for (n, m, _), is_unsat in by_formula.items():
        groups.setdefault((n, m), []).append(is_unsat)
    return [{"n": n, "m": m, "ratio": round(m / n, 4),
             "p_unsat": round(sum(v) / len(v), 4), "formulas": len(v)}
            for (n, m), v in sorted(groups.items())]


COMPARED = {  # comparison column suffix -> row field
    "proof_lemmas": "proof_lemmas",
    "proof_literals": "proof_literals",
    "core_lemmas": "drat_core_lemmas",
    "tree_nodes": "tree_nodes",
    "time_s": "time_s",
}


def compare(rows, baseline):
    """Each logger against the baseline, on formulas both proved UNSAT.

    For every metric: geomean of (logger / baseline), plus wins / ties / losses
    (a win is a strictly smaller value than the baseline's).
    """
    base = {r["id"]: r for r in rows if r["solver"] == baseline and r["status"] == "UNSAT"}
    groups = {}
    for r in rows:
        if r["solver"] != baseline and r["status"] == "UNSAT" and r["id"] in base:
            groups.setdefault((r["solver"], r["n"], r["m"]), []).append((r, base[r["id"]]))
    out = []
    for (solver, n, m), pairs in sorted(groups.items()):
        c = {"solver": solver, "baseline": baseline, "n": n, "m": m,
             "ratio": round(m / n, 4), "paired": len(pairs)}
        for name, field in COMPARED.items():
            vals = [(a.get(field), b.get(field)) for a, b in pairs
                    if a.get(field) is not None and b.get(field)]
            c[f"rel_{name}"] = _geomean([a / b for a, b in vals])
            c[f"wins_{name}"] = sum(a < b for a, b in vals)
            c[f"ties_{name}"] = sum(a == b for a, b in vals)
            c[f"losses_{name}"] = sum(a > b for a, b in vals)
        out.append(c)
    return out


def overall(rows, solvers, baseline):
    """One line per logger over the whole run."""
    base = {r["id"]: r for r in rows if r["solver"] == baseline and r["status"] == "UNSAT"}
    table = []
    for s in solvers:
        rs = [r for r in rows if r["solver"] == s]
        unsat = [r for r in rs if r["status"] == "UNSAT"]
        pairs = [(r, base[r["id"]]) for r in unsat if r["id"] in base]
        table.append({
            "solver": s, "runs": len(rs),
            "solved": sum(r["status"] in ("SAT", "UNSAT") for r in rs),
            "unsat": len(unsat),
            "timeout": sum(r["status"] in ("TIMEOUT", "PROOF_LIMIT") for r in rs),
            "error": sum(r["status"] == "ERROR" for r in rs),
            "total_tree_nodes": sum(r.get("tree_nodes") or 0 for r in unsat),
            "total_branches": sum(r.get("tree_inner_nodes") or 0 for r in unsat),
            "total_lemmas": sum(r.get("proof_lemmas") or 0 for r in unsat),
            "total_time_s": round(sum(r["time_s"] or 0 for r in rs
                                      if r["status"] in ("SAT", "UNSAT")), 3),
            "verified": sum(bool(r.get("drat_verified")) for r in unsat),
            "checked": sum("drat_verified" in r for r in unsat),
            "rel_proof_lemmas": None if s == baseline else _geomean(
                [a["proof_lemmas"] / b["proof_lemmas"] for a, b in pairs
                 if a.get("proof_lemmas") and b.get("proof_lemmas")]),
            "rel_core_lemmas": None if s == baseline else _geomean(
                [a["drat_core_lemmas"] / b["drat_core_lemmas"] for a, b in pairs
                 if a.get("drat_core_lemmas") and b.get("drat_core_lemmas")]),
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


def _fmt_ratio(x):
    """1.23x, 0.05x, 0.0012x: three significant digits, never rounded to 0.00x."""
    return "-" if x is None else f"{x:.3g}x"


def print_overall(table, baseline):
    w = max([len("logger")] + [len(t["solver"]) for t in table])
    print(f"{'logger':<{w}}  {'solved':>7} {'UNSAT':>6} {'T/O':>5} {'ERR':>4} "
          f"{'time s':>8} {'verified':>9}  {'tree nodes':>11} {'branches':>10} {'lemmas':>10} "
          f"{'lem/branch':>10}  {'proof vs base':>13} {'core vs base':>12}")
    for t in table:
        ver = f"{t['verified']}/{t['checked']}" if t["checked"] else "-"
        base = t["solver"] == baseline
        rel = "baseline" if base else _fmt_ratio(t["rel_proof_lemmas"])
        core = "baseline" if base else _fmt_ratio(t["rel_core_lemmas"])
        solved = f"{t['solved']}/{t['runs']}"
        branches = t["total_branches"]
        per_branch = f"{t['total_lemmas'] / branches:.3f}" if branches else "-"
        print(f"{t['solver']:<{w}}  {solved:>7} {t['unsat']:>6} {t['timeout']:>5} {t['error']:>4} "
              f"{t['total_time_s']:>8.2f} {ver:>9}  {t['total_tree_nodes']:>11} {branches:>10} "
              f"{t['total_lemmas']:>10} {per_branch:>10}  {rel:>13} {core:>12}")
    print("(tree nodes, branches and lemmas: totals over UNSAT formulas)")


# --------------------------------------------------------------------------
# Plots
# --------------------------------------------------------------------------

# Categorical colors in fixed order: logger i always gets SERIES[i].
SERIES = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100",
          "#e87ba4", "#008300", "#6250d6", "#e34948"]
SURFACE, INK, INK_2, GRID = "#fcfcfb", "#0b0b0b", "#52514e", "#e4e3df"


def _style(ax, title, ylabel, threshold, log=False, xlabel=True, threshold_label=True):
    ax.set_facecolor(SURFACE)
    ax.set_title(title, loc="left", fontsize=11, color=INK, pad=8)
    if xlabel:
        ax.set_xlabel("clauses per variable (m / n)", color=INK_2, fontsize=9)
    if ylabel:
        ax.set_ylabel(ylabel, color=INK_2, fontsize=9)
    if log:
        ax.set_yscale("log")
    ax.grid(True, color=GRID, linewidth=0.8)
    ax.set_axisbelow(True)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    for side in ("left", "bottom"):
        ax.spines[side].set_color(GRID)
    ax.tick_params(colors=INK_2, labelsize=8)
    if threshold:
        ax.axvline(threshold, color=INK_2, linewidth=1, linestyle=(0, (4, 3)))
        if threshold_label:
                ax.annotate(f"threshold {threshold:g}", xy=(threshold, 0),
                        xycoords=("data", "axes fraction"), xytext=(4, 4),
                        textcoords="offset points", va="bottom", fontsize=7, color=INK_2)


def _line(ax, pts, color, label, log):
    if log:  # zero has no position on a log axis
        pts = [(x, y) for x, y in pts if y is not None and y > 0]
    pts = sorted((x, y) for x, y in pts if y is not None)
    if not pts:
        return
    xs, ys = zip(*pts)
    ax.plot(xs, ys, color=color, linewidth=2, marker="o", markersize=5,
            markeredgecolor=SURFACE, markeredgewidth=1.5, label=label)


def _ratio_ticks(ax):
    """Label a log ratio axis 0.25x, 0.5x, 1x, 2x ... instead of powers of ten.
    (The default ticks stop being labelled when ratios go far below 1.)"""
    from matplotlib.ticker import FuncFormatter, LogLocator, NullFormatter, NullLocator
    # Powers of two, thinned out when the ratios span many of them.
    ax.yaxis.set_major_locator(LogLocator(base=2, numticks=9))
    ax.yaxis.set_minor_locator(NullLocator())
    ax.yaxis.set_major_formatter(FuncFormatter(lambda y, _: f"{y:.3g}x"))
    ax.yaxis.set_minor_formatter(NullFormatter())


def _legend(fig, solvers, colors):
    from matplotlib.lines import Line2D
    handles = [Line2D([], [], color=colors[s], linewidth=2, marker="o", markersize=5,
                      markeredgecolor=SURFACE, markeredgewidth=1.5) for s in solvers]
    top = 1 - 0.42 / fig.get_size_inches()[1]
    fig.legend(handles, solvers, loc="upper left", bbox_to_anchor=(0.005, top),
               ncol=min(len(solvers), 4), frameon=False, fontsize=9, labelcolor=INK_2)


def _facets(plt, ns, title, rows=1):
    cols = len(ns)
    fig, axes = plt.subplots(rows, cols, figsize=(max(4.2 * cols, 6.5), 3.8 * rows + 0.9),
                             facecolor=SURFACE, sharex=True, sharey="row", squeeze=False)
    # fig.text, not suptitle: tight_layout reserves extra room for a suptitle
    fig.text(0.01, 1 - 0.12 / fig.get_size_inches()[1], title, ha="left", va="top",
             fontsize=13, color=INK)
    return fig, axes


def _finish(fig, path, header_in=0.62):
    """Lay out the panels below a fixed-height header (title + legend)."""
    height = fig.get_size_inches()[1]
    fig.tight_layout(rect=(0, 0, 1, 1 - header_in / height))
    fig.savefig(path, dpi=150, facecolor=SURFACE)


def plot_all(rows, summary, comparison, phase, solvers, baseline, run_dir, threshold):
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
    ns = sorted({s["n"] for s in summary})
    plot_dir = Path(run_dir) / "plots"
    plot_dir.mkdir(exist_ok=True)
    written = []

    def save(fig, name):
        path = plot_dir / f"{name}.png"
        _finish(fig, path, 0.86 if len(solvers) > 4 else 0.62)   # room for a second legend row
        plt.close(fig)
        written.append(path)

    # 1. phase transition: one line per n (a property of the formulas, not the loggers)
    fig, ax = plt.subplots(figsize=(7.5, 4.5), facecolor=SURFACE)
    _style(ax, "P(UNSAT) by clause/variable ratio", "fraction UNSAT", threshold)
    # n is ordered, so a light-to-dark gray ramp (kept apart from the logger colors)
    ramp = ["#c9c8c2", "#a3a29c", "#7c7b76", "#52514e", "#2e2d2b", "#0b0b0b"]
    shown = ns[-len(ramp):]
    for n, shade in zip(shown, ramp[-len(shown):] if len(shown) > 1 else [INK_2]):
        _line(ax, [(p["ratio"], p["p_unsat"]) for p in phase if p["n"] == n], shade,
              f"n = {n}", False)
    ax.set_ylim(-0.03, 1.03)
    if len(ns) > 1:
        ax.legend(frameon=False, fontsize=9, labelcolor=INK_2)
    fig.tight_layout()
    fig.savefig(plot_dir / "phase_transition.png", dpi=150, facecolor=SURFACE)
    plt.close(fig)
    written.append(plot_dir / "phase_transition.png")

    # 2. per-logger metrics, faceted by n
    has_drat = any(s["median_core_lemmas"] is not None for s in summary)
    metrics = [
        ("solve_time", "Median solve time", "seconds", "median_time_s", True),
        ("tree_size", "Median DPLL tree size (SAT and UNSAT)", "nodes", "median_tree_nodes", True),
        ("lemmas_per_branch", "Median lemmas logged per branching node (UNSAT)", "lemmas / branch",
         "median_lemmas_per_branch", True),
        ("failed_literals", "Median failed literals found (SAT and UNSAT)", "failed literals",
         "median_failed_literals", True),
        ("search_effort", "Median lemmas logged (SAT and UNSAT)",
         "lemmas", "median_logged_lemmas", True),
        ("proof_lemmas", "Median raw proof length (UNSAT)", "lemmas", "median_proof_lemmas", True),
        ("proof_literals", "Median raw proof size (UNSAT)", "literals",
         "median_proof_literals", True),
        ("skipped_resolution", "Median share of inner nodes that reused a child's proof node "
         "(SAT and UNSAT)", "skipped / calls", "median_skipped_resolution_rate", False),
    ]
    if has_drat:
        metrics += [
            ("core_lemmas", "Median trimmed proof length (drat-trim core)", "lemmas",
             "median_core_lemmas", True),
            ("kept_share", "Share of the raw proof drat-trim kept", "kept / raw",
             "median_kept_frac", False),
        ]

    def metric_panel(ax, n, key, log):
        for s in solvers:
            _line(ax, [(r["ratio"], r[key]) for r in summary
                       if r["solver"] == s and r["n"] == n], colors[s], s, log)

    for name, title, ylabel, key, log in metrics:
        if not any(r[key] for r in summary):
            continue
        fig, axes = _facets(plt, ns, title)
        for j, n in enumerate(ns):
            ax = axes[0][j]
            _style(ax, f"n = {n}", ylabel + (" (log)" if log else "") if j == 0 else None,
                   threshold, log, threshold_label=(j == 0))
            metric_panel(ax, n, key, log)
            if key in ("median_kept_frac", "median_skipped_resolution_rate"):
                ax.set_ylim(-0.03, 1.03)
            if key == "median_lemmas_per_branch":
                ax.axhline(1, color=INK_2, linewidth=1, linestyle=(0, (4, 3)))
                if j == 0:
                    ax.annotate("one lemma per branch", xy=(1, 1), xycoords=("axes fraction", "data"),
                                xytext=(-4, 4), textcoords="offset points", ha="right", va="bottom",
                                fontsize=7, color=INK_2)
        if len(solvers) > 1:
            _legend(fig, solvers, colors)
        save(fig, name)

    # Lemmas against branching nodes: is a lemma logged at every branch?
    points = {s: [(r["tree_inner_nodes"], r["proof_lemmas"]) for r in rows
                  if r["solver"] == s and r["status"] == "UNSAT"
                  and r.get("tree_inner_nodes") and r.get("proof_lemmas")] for s in solvers}
    points = {s: p for s, p in points.items() if p}
    if points:
        cols = min(len(points), 3)
        panels = -(-len(points) // cols)
        fig, axes = plt.subplots(panels, cols, figsize=(4.2 * cols, 3.9 * panels + 0.5),
                                 facecolor=SURFACE, sharex=True, sharey=True, squeeze=False)
        everything = [v for p in points.values() for xy in p for v in xy]
        lo, hi = min(everything) * 0.8, max(everything) * 1.25
        flat = [ax for line in axes for ax in line]
        for ax, (s, pts) in zip(flat, points.items()):
            _style(ax, s, None, None, True, xlabel=False)
            ax.set_xscale("log")
            ax.plot([lo, hi], [lo, hi], color=INK_2, linewidth=1, linestyle=(0, (4, 3)))
            xs, ys = zip(*pts)
            ax.scatter(xs, ys, s=22, color=colors[s], alpha=0.6, edgecolors=SURFACE, linewidths=0.6)
            ax.set_xlim(lo, hi)
            ax.set_ylim(lo, hi)
            above = sum(y >= x for x, y in pts)
            ax.annotate(f"{above} of {len(pts)} formulas on or above the line",
                        xy=(0.97, 0.03), xycoords="axes fraction", ha="right", va="bottom",
                        fontsize=8, color=INK_2)
        for ax in flat[len(points):]:
            ax.set_visible(False)
        for ax in axes[-1]:
            ax.set_xlabel("branching nodes in the tree (log)", color=INK_2, fontsize=9)
        for line in axes:
            line[0].set_ylabel("lemmas logged (log)", color=INK_2, fontsize=9)
        fig.text(0.01, 1 - 0.12 / fig.get_size_inches()[1],
                 "Lemmas against branches, per UNSAT formula (dashed: one lemma per branch)",
                 ha="left", va="top", fontsize=13, color=INK)
        _finish(fig, plot_dir / "tree_vs_lemmas.png", header_in=0.42)
        plt.close(fig)
        written.append(plot_dir / "tree_vs_lemmas.png")

    # 3. paired comparisons against the baseline
    others = [s for s in solvers if s != baseline]
    rel_metrics = [("rel_proof_lemmas", "raw proof length"),
                   ("rel_proof_literals", "raw proof literals"),
                   ("rel_time_s", "solve time")]
    if has_drat:
        rel_metrics.insert(1, ("rel_core_lemmas", "trimmed proof length"))

    def rel_panel(ax, n, key, first=False):
        ax.axhline(1, color=INK_2, linewidth=1.2)
        if first:  # the baseline is the 1x line, not a colored series
            ax.annotate(f"{baseline} (baseline)", xy=(1, 1), xycoords=("axes fraction", "data"),
                        xytext=(-4, 4), textcoords="offset points", ha="right", va="bottom",
                        fontsize=7, color=INK_2)
        _ratio_ticks(ax)
        for s in others:
            _line(ax, [(c["ratio"], c[key]) for c in comparison
                       if c["solver"] == s and c["n"] == n], colors[s], s, True)

    if others:
        for key, what in rel_metrics:
            if not any(c[key] for c in comparison):
                continue
            fig, axes = _facets(plt, ns, f"{what.capitalize()} relative to {baseline} "
                                         f"(geometric mean of per-formula ratios; below 1 = smaller)")
            for j, n in enumerate(ns):
                ax = axes[0][j]
                _style(ax, f"n = {n}", f"x {baseline} (log)" if j == 0 else None, threshold, True,
                       threshold_label=(j == 0))
                rel_panel(ax, n, key, first=(j == 0))
            _legend(fig, others, colors)
            save(fig, "relative_" + key[4:])

        # scatter: one dot per formula both proved UNSAT
        base = {r["id"]: r for r in rows if r["solver"] == baseline and r["status"] == "UNSAT"}
        for s in others:
            pts = [(base[r["id"]]["proof_lemmas"], r["proof_lemmas"]) for r in rows
                   if r["solver"] == s and r["status"] == "UNSAT" and r["id"] in base
                   and r.get("proof_lemmas") and base[r["id"]].get("proof_lemmas")]
            if not pts:
                continue
            fig, ax = plt.subplots(figsize=(5.5, 5.5), facecolor=SURFACE)
            _style(ax, f"Raw proof length per formula", f"{s} (lemmas, log)", None, True,
                   xlabel=False)
            ax.set_xscale("log")
            ax.set_xlabel(f"{baseline} (lemmas, log)", color=INK_2, fontsize=9)
            xs, ys = zip(*pts)
            lo, hi = min(xs + ys) * 0.8, max(xs + ys) * 1.25
            ax.plot([lo, hi], [lo, hi], color=INK_2, linewidth=1, linestyle=(0, (4, 3)))
            ax.scatter(xs, ys, s=22, color=colors[s], alpha=0.6, edgecolors=SURFACE,
                       linewidths=0.6)
            ax.set_xlim(lo, hi)
            ax.set_ylim(lo, hi)
            below = sum(y < x for x, y in pts)
            ax.annotate(f"{below} of {len(pts)} formulas below the line\n"
                        f"({s} smaller)", xy=(0.97, 0.03), xycoords="axes fraction",
                        ha="right", va="bottom", fontsize=8, color=INK_2)
            fig.tight_layout()
            path = plot_dir / f"scatter_{s.replace('/', '_')}_vs_{baseline.replace('/', '_')}.png"
            fig.savefig(path, dpi=150, facecolor=SURFACE)
            plt.close(fig)
            written.append(path)

    # 4. cactus: how many formulas each logger solves within t seconds
    fig, ax = plt.subplots(figsize=(7.5, 4.5), facecolor=SURFACE)
    _style(ax, "Formulas solved within a time limit", "solve time (s, log)", None, True,
           xlabel=False)
    ax.set_xlabel("formulas solved", color=INK_2, fontsize=9)
    for s in solvers:
        ts = sorted(r["time_s"] for r in rows if r["solver"] == s
                    and r["status"] in ("SAT", "UNSAT") and r["time_s"])
        if ts:
            ax.plot(range(1, len(ts) + 1), ts, color=colors[s], linewidth=2, label=s)
    if len(solvers) > 1:
        ax.legend(frameon=False, fontsize=9, labelcolor=INK_2)
    fig.tight_layout()
    fig.savefig(plot_dir / "cactus.png", dpi=150, facecolor=SURFACE)
    plt.close(fig)
    written.append(plot_dir / "cactus.png")

    # 5. overview: headline rows x one column per n
    rows_spec = [("median_time_s", "solve time (s)", "metric"),
                 ("median_tree_nodes", "tree nodes", "metric"),
                 ("median_proof_lemmas", "raw proof lemmas", "metric")]
    if has_drat:
        rows_spec.append(("median_core_lemmas", "trimmed proof lemmas", "metric"))
    if others:
        rows_spec.append(("rel_proof_lemmas", f"proof length / {baseline}", "rel"))
    fig, axes = _facets(plt, ns, "Logger comparison" if others else f"Logger: {solvers[0]}",
                        rows=len(rows_spec))
    for i, (key, label, kind) in enumerate(rows_spec):
        for j, n in enumerate(ns):
            ax = axes[i][j]
            _style(ax, f"n = {n}" if i == 0 else "", f"{label} (log)" if j == 0 else None,
                   threshold, True, xlabel=(i == len(rows_spec) - 1),
                   threshold_label=(i == 0 and j == 0))
            if kind == "metric":
                metric_panel(ax, n, key, True)
            else:
                rel_panel(ax, n, key, first=(j == 0))
    if len(solvers) > 1:
        _legend(fig, solvers, colors)
    save(fig, "overview")
    return written


# --------------------------------------------------------------------------

def main():
    p = argparse.ArgumentParser(description="Measure, compare and plot a benchmark run.",
                                formatter_class=argparse.ArgumentDefaultsHelpFormatter)
    p.add_argument("run_dir", help="folder written by random-k-sat.py")
    p.add_argument("--verify", action="store_true", help="check every proof with drat-trim")
    p.add_argument("--baseline", default=None,
                   help="logger the others are compared against (default: first in the run)")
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
    baseline = args.baseline or solvers[0]
    if baseline not in solvers:
        sys.exit(f"--baseline {baseline} is not one of {solvers}")
    k = info.get("k") or rows[0]["k"]
    threshold = info.get("threshold") or THRESHOLDS.get(k)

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
    summary = sorted(summarize(rows), key=lambda s: (solvers.index(s["solver"]), s["n"], s["m"]))
    comparison = compare(rows, baseline) if len(solvers) > 1 else []
    phase = phase_transition(rows)
    table = overall(rows, solvers, baseline)

    write_csv(out_dir / "metrics.csv", rows)
    write_csv(out_dir / "summary.csv", summary)
    if comparison:
        write_csv(out_dir / "comparison.csv", comparison)

    print_overall(table, baseline)
    if args.verify:
        bad = [r for r in rows if r["status"] == "UNSAT" and "drat_verified" in r
               and not r["drat_verified"] and not r.get("drat_timed_out")]
        timed_out = [r for r in rows if r.get("drat_timed_out")]
        missing = [r for r in rows if r["status"] == "UNSAT" and "proof_bytes" not in r]
        print(f"\ndrat-trim: {sum(1 for r in rows if r.get('drat_verified'))} verified, "
              f"{len(bad)} not verified, {len(timed_out)} ran out of checking time")
        for r in bad[:10]:
            print(f"  {r['solver']} {r['id']}: {r.get('drat_verdict')}")
        if missing:
            print(f"  {len(missing)} UNSAT answers had no proof file")

    if not args.no_plots:
        for path in plot_all(rows, summary, comparison, phase, solvers, baseline,
                             out_dir, threshold):
            print(f"plot: {path}")
    print(f"metrics: {out_dir / 'metrics.csv'}\nsummary: {out_dir / 'summary.csv'}")
    if comparison:
        print(f"comparison: {out_dir / 'comparison.csv'}")


if __name__ == "__main__":
    main()