#!/usr/bin/env python3
"""
Measure and plot the DPLL loggers in a random-k-sat.py run.

    python benchmark/visualize-benchmarks.py <run>             # metrics + plots
    python benchmark/visualize-benchmarks.py <run> --verify    # + drat-trim / lrat-trim

--verify checks each proof with the checker for its format: a DRAT proof (<formula>.drat, from
failed paths) with drat-trim, an LRAT proof (<formula>.lrat, from resolution refutation, in
up-fld and up-fld-hbr) with lrat-trim, and times the check.

Reads   <run>/results.csv, <run>/run.json, <run>/cnf/, <run>/proofs/<logger>/
Writes  <run>/metrics.csv   one row per (formula, logger), with the checker's results (--verify)
        <run>/trimmed-proofs/<logger>/<formula>.drat or .lrat
                            with --verify: each verified proof as its checker trimmed it,
                            only the lemmas it needed (drat-trim -l, or lrat-trim's output
                            proof, in ASCII; no comments)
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
    core_lemmas       lemmas the checker needed (core)      UNSAT           --verify
    lemmas_removed    logged - core: lemmas the checker     UNSAT           --verify
                      found unnecessary
    removed_share     100 * lemmas_removed / lemmas_logged: UNSAT           --verify
                      % of logged lemmas the checker removed
    check_time        checking time (s): drat-trim for      UNSAT           --verify
                      DRAT, lrat-trim for LRAT (checker column)

Also: phase_transition (P(UNSAT) by ratio), cactus (formulas solved within a
time limit), overview (the headline metrics at the largest n of each k), and
removed_share_overall (--verify: one panel per k and n, per logger the % of its
logged lemmas the checker removed, pooled over the formulas verified for every
logger at that n; the same numbers are printed and written to removed_by_n.csv).

Every logger at a ratio is compared on the same formulas, so one that times out
on the hardest formulas can't look better for it. Solve and wall time: the
median over every formula, a run that didn't finish (timeout, proof size limit,
error) counted as infinitely slow, so the median is exact; a point is left out
when half or more didn't finish. Every other metric: the median over the
formulas every logger at that ratio finished (proved UNSAT, verified), which
summary.csv counts in common_finished / common_unsat / common_verified. A point
where some logger didn't finish some formula is drawn hollow. The console totals
use the formulas every logger finished over the whole run. Counts (lemmas,
nodes, ...) use a scale that is linear below 1 and log above, so 0 is drawn.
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
REPO = HERE.parent
THRESHOLDS = {2: 1.0, 3: 4.267, 4: 9.931, 5: 21.117, 6: 43.37, 7: 87.79}

# name -> (row field, title, unit, pool, scale)
#
# Every logger at a ratio is compared on the same formulas, so a logger that times out on the
# hard ones can't look better for it (see summarize). The pools, per (k, n, m):
#   time      every formula attempted; a run that didn't finish (timeout, proof size limit,
#             error) counts as infinitely slow, which keeps the median exact
#   finished  the formulas every logger attempting this ratio solved
#   unsat     the formulas every logger attempting this ratio proved UNSAT
#   verified  of those, the ones the checker (drat-trim, lrat-trim) verified for every logger (--verify)
# scale: "log", "symlog" (a count, where 0 is a real value: linear below 1, log above), or
# "linear".
METRICS = {
    "solve_time": ("time_s", "Solve time", "seconds", "time", "log"),
    "wall_time": ("wall_s", "Wall time (whole process)", "seconds", "time", "log"),
    "tree_nodes": ("tree_nodes", "Search tree nodes", "nodes", "finished", "symlog"),
    "failed_literals": ("failed_literals", "Failed literals found", "literals", "finished", "symlog"),
    "hbr_clauses": ("hbr_clauses", "Clauses learned by hyper binary resolution", "clauses",
                    "finished", "symlog"),
    "skipped_resolution": ("skipped_resolution_rate",
                           "Inner nodes reusing a child's refutation",
                           "skipped / inductive steps", "finished", "linear"),
    "lemmas_logged": ("logged_lemmas", "Lemmas logged", "lemmas", "unsat", "symlog"),
    "proof_literals": ("proof_literals", "Proof size", "literals", "unsat", "symlog"),
    "core_lemmas": ("core_lemmas", "Core lemmas (drat-trim / lrat-trim)", "lemmas", "verified", "symlog"),
    "lemmas_removed": ("removed_lemmas", "Lemmas removed by drat-trim / lrat-trim", "lemmas", "verified",
                       "symlog"),
    "removed_share": ("removed_pct", "Logged lemmas removed by drat-trim / lrat-trim",
                      "% of logged lemmas", "verified", "linear"),
    "check_time": ("check_s", "Proof checking time (drat-trim for DRAT, lrat-trim for LRAT)", "seconds",
                   "unsat", "log"),
}
POOL_TEXT = {"time": "all formulas, unfinished runs as infinitely slow",
             "finished": "formulas every logger solved",
             "unsat": "UNSAT formulas every logger proved",
             "verified": "UNSAT formulas verified for every logger"}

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

def proof_size(path, lrat=False):
    """(lemmas, literals) in a DRAT or LRAT proof, ignoring deletion and comment lines. An LRAT
    lemma's literals are those between its ID and the first 0, before its hints."""
    lemmas = literals = 0
    with open(path) as f:
        for line in f:
            tokens = line.split()
            if not tokens or line.startswith(("d", "c")) or (lrat and tokens[1] == "d"):
                continue
            lemmas += 1
            literals += tokens.index("0", 1) - 1 if lrat else len(tokens) - 1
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


def find_lrat_trim():
    """LRAT_TRIM env var, else <repo>/bin/lrat-trim, else lrat-trim on PATH."""
    if os.environ.get("LRAT_TRIM"):
        return os.environ["LRAT_TRIM"]
    candidate = REPO / "bin" / "lrat-trim"
    if candidate.exists():
        return str(candidate)
    from shutil import which
    return which("lrat-trim")


_LEMMAS_RE = re.compile(r"^c (\d+) of (\d+) lemmas in core")
_LRAT_CORE_RE = re.compile(r"^c trimmed (\d+) added clauses in original proof to (\d+) clauses")


def drat_trim_check(cnf_path, proof_path, drat_trim, timeout=60, trimmed_path=None):
    """Check one proof with drat-trim.

    verdict      VERIFIED, TIMEOUT (ran out of checking time) or FAILED (anything else,
                 including a crash: drat-trim can segfault on bad proofs)
    check_s      wall-clock checking time
    core_lemmas  lemmas drat-trim needed (= trimmed proof length)

    With `trimmed_path`, drat-trim writes the trimmed proof there (-l). It's kept only if
    the proof verified: otherwise it would be partial.
    """
    command = [drat_trim, str(cnf_path), str(proof_path), "-t", str(int(timeout))]
    if trimmed_path is not None:
        trimmed_path.parent.mkdir(parents=True, exist_ok=True)
        trimmed_path.unlink(missing_ok=True)   # from an earlier --verify
        command += ["-l", str(trimmed_path)]
    start = time.perf_counter()
    try:
        proc = subprocess.run(command, capture_output=True, timeout=timeout + 5)
    except subprocess.TimeoutExpired:
        if trimmed_path is not None:
            trimmed_path.unlink(missing_ok=True)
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
    if trimmed_path is not None and verdict != "VERIFIED":
        trimmed_path.unlink(missing_ok=True)
    return {"verdict": verdict, "check_s": round(elapsed, 4),
            "core_lemmas": core if verdict == "VERIFIED" else None}


def lrat_trim_check(cnf_path, proof_path, lrat_trim, timeout=60, trimmed_path=None):
    """Check one LRAT proof with lrat-trim, the counterpart of drat_trim_check (same results).

    lrat-trim checks the proof and, given an output file, writes it trimmed (in ASCII), in the
    one call that is timed. It exits with 20 once it has checked the empty clause, after
    "s VERIFIED". It has no time limit of its own, so the process is stopped at `timeout`.
    core_lemmas is how many of the proof's added clauses the trimmed proof keeps.
    """
    command = [lrat_trim, "--ascii", str(cnf_path), str(proof_path)]
    if trimmed_path is not None:
        trimmed_path.parent.mkdir(parents=True, exist_ok=True)
        trimmed_path.unlink(missing_ok=True)   # from an earlier --verify
        command.append(str(trimmed_path))
    start = time.perf_counter()
    try:
        proc = subprocess.run(command, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        if trimmed_path is not None:
            trimmed_path.unlink(missing_ok=True)
        return {"verdict": "TIMEOUT", "check_s": timeout, "core_lemmas": None}
    elapsed = time.perf_counter() - start
    out = proc.stdout.decode(errors="replace")
    verified = proc.returncode == 20 and any(l == "s VERIFIED" for l in out.splitlines())
    verdict = "VERIFIED" if verified else "FAILED"
    core = next((int(mt.group(2)) for l in out.splitlines() if (mt := _LRAT_CORE_RE.match(l))), None)
    if trimmed_path is not None and verdict != "VERIFIED":
        trimmed_path.unlink(missing_ok=True)
    return {"verdict": verdict, "check_s": round(elapsed, 4),
            "core_lemmas": core if verdict == "VERIFIED" else None}


def proof_ext(row):
    """The proof's format, as random-k-sat.py named its file: "lrat" or "drat" (runs from before
    LRAT have no proof_format: DRAT)."""
    return row.get("proof_format") or "drat"


def proof_path(run_dir, row):
    return Path(run_dir) / "proofs" / row["solver"] / f"{row['id']}.{proof_ext(row)}"


def trimmed_proof_path(run_dir, row):
    """Where --verify keeps the proof as its checker trimmed it."""
    return Path(run_dir) / "trimmed-proofs" / row["solver"] / f"{row['id']}.{proof_ext(row)}"


def measure(run_dir, rows, verify=False, drat_trim=None, jobs=4, timeout=60, lrat_trim=None):
    """Fill in proof sizes, and with `verify` the checker's results, of every UNSAT row
    with a proof: drat-trim for a DRAT proof, lrat-trim for an LRAT one (the `checker` column).
    drat-trim's own lemma total counts one more than the file holds, so the share removed is
    taken against the lemmas logged."""
    unsat = [r for r in rows if r["status"] == "UNSAT" and proof_path(run_dir, r).exists()]
    for r in unsat:
        if r.get("logged_lemmas") is None or r.get("proof_literals") is None:
            r["logged_lemmas"], r["proof_literals"] = proof_size(proof_path(run_dir, r),
                                                                 proof_ext(r) == "lrat")
    if verify:
        def check(r):
            lrat = proof_ext(r) == "lrat"
            r["checker"] = "lrat-trim" if lrat else "drat-trim"
            return r, (lrat_trim_check if lrat else drat_trim_check)(
                Path(run_dir) / "cnf" / f"{r['id']}.cnf", proof_path(run_dir, r),
                lrat_trim if lrat else drat_trim, timeout, trimmed_proof_path(run_dir, r))
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for r, res in pool.map(check, unsat):
                r.update(res)
                if res["core_lemmas"] is not None and r["logged_lemmas"]:
                    r["removed_lemmas"] = max(0, r["logged_lemmas"] - res["core_lemmas"])
                    r["removed_pct"] = round(100 * r["removed_lemmas"] / r["logged_lemmas"], 2)
    return rows


# --------------------------------------------------------------------------
# Aggregation
# --------------------------------------------------------------------------

def _median(xs):
    xs = [x for x in xs if x is not None]
    return statistics.median(xs) if xs else None


def _verified(r):
    return r.get("core_lemmas") is not None


def common_ids(rows):
    """(k, n, m) -> pool -> the formulas every logger that attempted (k, n, m) has in that pool
    (see METRICS). A logger dropped before (k, n, m) has no rows there and doesn't count."""
    by_ratio = {}
    for r in rows:
        by_ratio.setdefault((r["k"], r["n"], r["m"]), {}).setdefault(r["id"], []).append(r)
    out = {}
    for key, formulas in by_ratio.items():
        out[key] = {
            "finished": {i for i, rs in formulas.items() if all(r["status"] in ("SAT", "UNSAT") for r in rs)},
            "unsat": {i for i, rs in formulas.items() if all(r["status"] == "UNSAT" for r in rs)},
            "verified": {i for i, rs in formulas.items()
                         if all(r["status"] == "UNSAT" and _verified(r) for r in rs)},
            "all": set(formulas),
        }
    return out


def summarize(rows):
    """One row per (solver, k, n, m): counts and the median of every metric, each over the
    formulas of its pool (see METRICS), the same formulas for every logger. `incomplete` is
    set when some logger didn't finish some formula at this ratio, so a pool left formulas out
    (or, for times, counted them as infinitely slow): the plots draw such points hollow."""
    groups = {}
    for r in rows:
        groups.setdefault((r["solver"], r["k"], r["n"], r["m"]), []).append(r)
    common = common_ids(rows)
    out = []
    for (solver, k, n, m), rs in groups.items():
        ids = common[(k, n, m)]
        pools = {"finished": [r for r in rs if r["id"] in ids["finished"]],
                 "unsat": [r for r in rs if r["id"] in ids["unsat"]],
                 "verified": [r for r in rs if r["id"] in ids["verified"]]}
        s = {"solver": solver, "k": k, "n": n, "m": m, "ratio": round(m / n, 4),
             "count": len(rs), "sat": sum(r["status"] == "SAT" for r in rs),
             "unsat": sum(r["status"] == "UNSAT" for r in rs),
             "timeout": sum(r["status"] in TIMED_OUT for r in rs),
             "error": sum(r["status"] == "ERROR" for r in rs),
             "common_finished": len(pools["finished"]), "common_unsat": len(pools["unsat"]),
             "common_verified": len(pools["verified"]),
             "incomplete": len(ids["finished"]) < len(ids["all"])}
        for name, (field, _, _, pool, _) in METRICS.items():
            if pool == "time":
                values = [r.get(field) if r["status"] in ("SAT", "UNSAT") else math.inf for r in rs]
                med = _median(values)
                s[f"median_{name}"] = None if med is None or math.isinf(med) else med
            else:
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


def common_overall(rows, solvers):
    """pool -> the formulas every logger in `solvers` has in that pool (see METRICS), over the
    whole run: what the totals compare, so a logger isn't credited for formulas it skipped."""
    by_id = {}
    for r in rows:
        by_id.setdefault(r["id"], {})[r["solver"]] = r
    full = {i: d for i, d in by_id.items() if all(s in d for s in solvers)}
    return {
        "finished": {i for i, d in full.items() if all(r["status"] in ("SAT", "UNSAT") for r in d.values())},
        "unsat": {i for i, d in full.items() if all(r["status"] == "UNSAT" for r in d.values())},
        "verified": {i for i, d in full.items()
                     if all(r["status"] == "UNSAT" and _verified(r) for r in d.values())},
    }


def overall(rows, solvers):
    """One line per logger over the whole run. Counts are the logger's own; the time, lemma and
    drat-trim totals are over the formulas every logger finished (common_overall)."""
    common = common_overall(rows, solvers)
    table = []
    for s in solvers:
        rs = [r for r in rows if r["solver"] == s]
        unsat = [r for r in rs if r["status"] == "UNSAT"]
        cored = [r for r in rs if r["id"] in common["verified"] and r.get("logged_lemmas")]
        logged = sum(r["logged_lemmas"] for r in cored)
        table.append({
            "solver": s, "runs": len(rs),
            "solved": sum(r["status"] in ("SAT", "UNSAT") for r in rs),
            "unsat": len(unsat),
            "timeout": sum(r["status"] in TIMED_OUT for r in rs),
            "error": sum(r["status"] == "ERROR" for r in rs),
            "time_s": round(sum(r["time_s"] or 0 for r in rs if r["id"] in common["finished"]), 3),
            "logged": sum(r.get("logged_lemmas") or 0 for r in rs if r["id"] in common["unsat"]),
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


def print_overall(table, common):
    print(f"time s: over the {len(common['finished'])} formulas every logger solved; logged: over "
          f"the {len(common['unsat'])} every logger proved UNSAT; core and removed: over the "
          f"{len(common['verified'])} verified for every logger")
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
    if log == "symlog":   # counts: 0 is a real value (call _floor after plotting)
        ax.set_yscale("symlog", linthresh=1)
    elif log is True or log == "log":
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


# Metrics whose 0 is a real value to plot (a logger none of whose lemmas drat-trim removed),
# not a sign the metric wasn't measured.
KEEP_ZEROS = ("removed_share",)
SCALE_TEXT = {"log": " (log)", "symlog": " (log above 1)", "linear": ""}


def _floor(ax, log):
    """A count axis starts at 0, once the data has set the top."""
    if log == "symlog" and ax.has_data():
        ax.set_ylim(bottom=0)


def _linear_ylim(name):
    """The y range of a metric plotted on a linear scale: a share, or a percentage."""
    return (-3, 103) if METRICS[name][2].startswith("%") else (-0.03, 1.03)


def _line(ax, pts, color, label, log):
    """pts: (x, y) or (x, y, hollow). A hollow point is one where some logger didn't finish
    some formula (see summarize). On a log scale a y <= 0 can't be drawn: the scales are chosen
    so that only a time could be 0, which a solver never reports."""
    pts = [p if len(p) == 3 else (*p, False) for p in pts]
    pts = [p for p in pts if p[1] is not None and (p[1] > 0 or log != "log")]
    if not pts:
        return False
    pts.sort()
    xs, ys, hollow = zip(*pts)
    ax.plot(xs, ys, color=color, linewidth=2, label=label)
    for filled in (True, False):
        sel = [(x, y) for x, y, h in pts if h != filled]
        if sel:
            ax.plot(*zip(*sel), linestyle="none", marker="o", markersize=4 if filled else 5,
                    markerfacecolor=color if filled else SURFACE, markeredgecolor=color if not filled else SURFACE,
                    markeredgewidth=1.2)
    return True


def _legend(fig, labels, colors):
    from matplotlib.lines import Line2D
    handles = [Line2D([], [], color=colors[s], linewidth=2, marker="o", markersize=5,
                      markeredgecolor=SURFACE, markeredgewidth=1.5) for s in labels]
    top = 1 - 0.42 / fig.get_size_inches()[1]
    # as many columns as fit across the figure (a label is about 0.075 in per character)
    col_in = 0.6 + 0.075 * max(len(s) for s in labels)
    ncol = max(1, min(len(labels), 4, int(fig.get_size_inches()[0] // col_in)))
    fig.legend(handles, labels, loc="upper left", bbox_to_anchor=(0.005, top),
               ncol=ncol, frameon=False, fontsize=9, labelcolor=INK_2)
    fig.legend_rows = -(-len(labels) // ncol)   # _finish leaves room for them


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
    header_in += 0.22 * (getattr(fig, "legend_rows", 1) - 1)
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
        return [(r["ratio"], r[key], r["incomplete"]) for r in summary
                if r["solver"] == solver and r["k"] == k and r["n"] == n]

    # 1. every metric: rows = k, columns = n
    for name, (_, title, unit, pool, log) in METRICS.items():
        key = f"median_{name}"
        if not any(r[key] if name not in KEEP_ZEROS else r[key] is not None for r in summary):
            continue  # not measured in this run (no --verify, or Python loggers only)
        if name == "skipped_resolution":
            # a real 0 is worth seeing here; failed paths' placeholder 0 isn't
            paths = paths or {}
            shown = [s for s in solvers
                     if "resolution" in s or "resolution" in paths.get(s, "")]
        elif name in KEEP_ZEROS:
            shown = [s for s in solvers if any(r[key] is not None for r in summary if r["solver"] == s)]
        else:
            shown = [s for s in solvers if any(r[key] for r in summary if r["solver"] == s)]
        if not shown:
            continue
        fig, axes = _grid(plt, len(ks), ncols, f"{title}: median per ratio ({POOL_TEXT[pool]})")
        for i, k in enumerate(ks):
            for j in range(ncols):
                ax = axes[i][j]
                if j >= len(ns[k]):
                    ax.set_visible(False)
                    continue
                n = ns[k][j]
                _style(ax, f"k = {k}, n = {n}",
                       f"{unit}{SCALE_TEXT[log]}" if j == 0 else None,
                       thresholds.get(k), log, xlabel=(i == len(ks) - 1),
                       threshold_label=(j == 0))
                drawn = [_line(ax, series(key, k, n, s), colors[s], s, log) for s in shown]
                if not any(drawn):
                    ax.annotate("no finished runs", xy=(0.5, 0.5), xycoords="axes fraction",
                                ha="center", va="center", fontsize=9, color=INK_2)
                if log == "linear":
                    ax.set_ylim(*_linear_ylim(name))
                _floor(ax, log)
            if log != "linear":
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
            # a run reported as 0 s still counts as solved: drawn at 1 microsecond
            ts = sorted(max(r["time_s"] or 0, 1e-6) for r in rows if r["solver"] == s and r["k"] == k
                        and r["status"] in ("SAT", "UNSAT"))
            if ts:
                ax.plot(range(1, len(ts) + 1), ts, color=colors[s], linewidth=2, label=s)
    _legend(fig, solvers, colors)
    save(fig, "cactus")

    # 4. overview: headline metrics (rows) at the largest n of each k (columns)
    headline = [m for m in ("solve_time", "tree_nodes", "lemmas_logged", "core_lemmas", "removed_share")
                if any(r[f"median_{m}"] if m not in KEEP_ZEROS else r[f"median_{m}"] is not None
                       for r in summary)]
    fig, axes = _grid(plt, len(headline), len(ks), "Overview: largest n of each k")
    for i, name in enumerate(headline):
        _, title, unit, _, log = METRICS[name]
        for j, k in enumerate(ks):
            ax = axes[i][j]
            n = ns[k][-1]
            _style(ax, f"k = {k}, n = {n}" if i == 0 else "",
                   f"{title.split(' (')[0].lower()}{SCALE_TEXT[log]}" if j == 0 else None,
                   thresholds.get(k), log, xlabel=(i == len(headline) - 1),
                   threshold_label=(i == 0 and j == 0))
            for s in solvers:
                _line(ax, series(f"median_{name}", k, n, s), colors[s], s, log)
            if log == "linear":
                ax.set_ylim(*_linear_ylim(name))
            _floor(ax, log)
    _legend(fig, solvers, colors)
    save(fig, "overview")

    # 5. removed_share_overall: per (k, n), per logger, pooled over the formulas verified for
    #    every logger at that n (removed_by_n)
    by_n = removed_by_n(rows, solvers)
    if by_n:
        fig, axes = _grid(plt, len(ks), ncols,
                          "Logged lemmas removed by drat-trim / lrat-trim, per n (UNSAT formulas verified for every logger)",
                          panel_w=max(4.0, 1.1 * len(solvers) + 1.5))
        for i, k in enumerate(ks):
            for j in range(ncols):
                ax = axes[i][j]
                if j >= len(ns[k]) or (k, ns[k][j]) not in by_n:
                    ax.set_visible(False)
                    continue
                n = ns[k][j]
                cell = by_n[(k, n)]
                _style(ax, f"k = {k}, n = {n} ({cell['formulas']} formulas)",
                       "% of logged lemmas" if j == 0 else None, None, False, xlabel=False)
                shown = [s for s in solvers if s in cell["pct"]]
                for x, s in enumerate(shown):
                    pct = cell["pct"][s]
                    ax.bar(x, pct, width=0.6, color=colors[s])
                    ax.annotate(f"{pct:.1f}%", xy=(x, pct), xytext=(0, 3), textcoords="offset points",
                                ha="center", va="bottom", fontsize=8, color=INK)
                ax.set_xticks(range(len(shown)))
                ax.set_xticklabels(shown, rotation=20, ha="right", fontsize=8, color=INK_2)
                ax.set_xlim(-0.6, max(len(shown), 1) - 0.4)
                ax.set_ylim(0, 105)
                ax.grid(False, axis="x")
        _finish(fig, plot_dir / "removed_share_overall.png", header_in=0.4)   # no legend: the bars are named
        plt.close(fig)
        written.append(plot_dir / "removed_share_overall.png")
    return written


def removed_by_n(rows, solvers):
    """(k, n) -> {"formulas": count, "pct": {solver: % removed}}: for each logger,
    100 * (1 - sum core / sum logged) over the same formulas for every logger: those at (k, n)
    that every logger which ran at (k, n) proved UNSAT and its checker verified. Each proof weighs
    by its size, unlike the medians. A logger that sat out (k, n) altogether isn't shown there;
    one that ran some of it restricts the formulas for all. (k, n) without such formulas is
    left out."""
    by_cell = {}
    for r in rows:
        if r["solver"] in solvers:
            by_cell.setdefault((r["k"], r["n"]), {}).setdefault(r["id"], {})[r["solver"]] = r
    out = {}
    for (k, n), formulas in sorted(by_cell.items()):
        present = [s for s in solvers if any(s in d for d in formulas.values())]
        ids = [i for i, d in formulas.items()
               if all(s in d and d[s]["status"] == "UNSAT" and _verified(d[s]) and d[s].get("logged_lemmas")
                      for s in present)]
        if not ids:
            continue
        pct = {}
        for s in present:
            logged = sum(formulas[i][s]["logged_lemmas"] for i in ids)
            core = sum(formulas[i][s]["core_lemmas"] for i in ids)
            pct[s] = 100 * (1 - core / logged)
        out[(k, n)] = {"formulas": len(ids), "pct": pct}
    return out


def print_removed_by_n(by_n, solvers):
    if not by_n:
        return
    w = max(len(s) for s in solvers)
    cells = sorted(by_n)
    print("\nlemmas removed by drat-trim / lrat-trim, per n (formulas verified for every logger at that n):")
    print(f"{'logger':<{w}}  " + " ".join(f"{f'k{k} n{n}':>10}" for k, n in cells))
    print(f"{'formulas':<{w}}  " + " ".join(f"{by_n[c]['formulas']:>10}" for c in cells))
    for s in solvers:
        print(f"{s:<{w}}  " + " ".join(f"{by_n[c]['pct'][s]:>9.1f}%" if s in by_n[c]["pct"] else f"{'-':>10}"
                                        for c in cells))


# --------------------------------------------------------------------------

def main():
    p = argparse.ArgumentParser(description="Measure and plot a benchmark run.",
                                formatter_class=argparse.ArgumentDefaultsHelpFormatter)
    p.add_argument("run_dir", help="folder written by random-k-sat.py")
    p.add_argument("--verify", action="store_true",
                   help="check every proof: DRAT with drat-trim, LRAT with lrat-trim")
    p.add_argument("--solvers", nargs="+", default=None,
                   help="only analyse these loggers (labels as in results.csv)")
    p.add_argument("--jobs", type=int, default=os.cpu_count() or 4,
                   help="parallel proof checks")
    p.add_argument("--check-timeout", type=float, default=60, help="seconds per proof check")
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

    drat_trim = lrat_trim = None
    if args.verify:
        formats = {proof_ext(r) for r in rows if r["status"] == "UNSAT"}
        if "drat" in formats:
            drat_trim = find_drat_trim()
            if not drat_trim or not Path(drat_trim).exists():
                sys.exit("drat-trim not found: build it with 'make' at the repo root "
                         "or set DRAT_TRIM=/path/to/drat-trim")
            print(f"checking DRAT proofs with {drat_trim} ...")
        if "lrat" in formats:
            lrat_trim = find_lrat_trim()
            if not lrat_trim or not Path(lrat_trim).exists():
                sys.exit("lrat-trim not found: build it with 'make' at the repo root "
                         "or set LRAT_TRIM=/path/to/lrat-trim")
            print(f"checking LRAT proofs with {lrat_trim} ...")

    # A subset gets its own folder so it never overwrites the full analysis.
    out_dir = run_dir
    if args.solvers:
        out_dir = run_dir / "subsets" / "+".join(s.replace("/", "_") for s in solvers)
        out_dir.mkdir(parents=True, exist_ok=True)

    measure(run_dir, rows, args.verify, drat_trim, args.jobs, args.check_timeout, lrat_trim)
    summary = sorted(summarize(rows),
                     key=lambda s: (solvers.index(s["solver"]), s["k"], s["n"], s["m"]))
    phase = phase_transition(rows)

    write_csv(out_dir / "metrics.csv", rows)
    write_csv(out_dir / "summary.csv", summary)

    print_overall(overall(rows, solvers), common_overall(rows, solvers))
    by_n = removed_by_n(rows, solvers)
    print_removed_by_n(by_n, solvers)
    if by_n:
        write_csv(out_dir / "removed_by_n.csv",
                  [{"k": k, "n": n, "solver": s, "formulas": c["formulas"], "removed_pct": round(p, 4)}
                   for (k, n), c in sorted(by_n.items()) for s, p in c["pct"].items()])
    if args.verify:
        checked = [r for r in rows if "verdict" in r]
        bad = [r for r in checked if r["verdict"] == "FAILED"]
        slow = sum(r["verdict"] == "TIMEOUT" for r in checked)
        missing = [r for r in rows if r["status"] == "UNSAT" and r.get("logged_lemmas") is None]
        print(f"\nproof checks: {sum(r['verdict'] == 'VERIFIED' for r in checked)} verified, "
              f"{len(bad)} not verified, {slow} ran out of checking time")
        for checker in ("drat-trim", "lrat-trim"):
            mine = [r for r in checked if r["checker"] == checker]
            if mine:
                print(f"  {checker}: {sum(r['verdict'] == 'VERIFIED' for r in mine)} verified, "
                      f"{sum(r['verdict'] == 'FAILED' for r in mine)} not verified, "
                      f"{sum(r['verdict'] == 'TIMEOUT' for r in mine)} ran out of checking time, "
                      f"{sum(r['check_s'] for r in mine):.2f} s checking")
        for r in bad[:10]:
            print(f"  {r['solver']} {r['id']} ({r['checker']})")
        if missing:
            print(f"  {len(missing)} UNSAT answers had no proof file")

    if not args.no_plots:
        paths = {s["label"]: s.get("path", "") for s in info["solvers"]}
        for path in plot_all(rows, summary, phase, solvers, info["thresholds"], out_dir, paths):
            print(f"plot: {path}")
    print(f"metrics: {out_dir / 'metrics.csv'}\nsummary: {out_dir / 'summary.csv'}")


if __name__ == "__main__":
    main()
