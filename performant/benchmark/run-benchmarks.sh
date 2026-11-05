#!/usr/bin/env bash
# Benchmark the C DPLL loggers on random k-SAT, analyse and plot the results, and
# save everything from the run in one folder plus an archive. Modelled on
# benchmark/run-benchmarks.sh. Builds the solvers first if needed.
#
# Usage:
#   performant/benchmark/run-benchmarks.sh [random-k-sat.py options]
#
# Examples:
#   performant/benchmark/run-benchmarks.sh                         # every logger found
#   performant/benchmark/run-benchmarks.sh --solver failed-paths-up --solver failed-paths-up-fld
#   performant/benchmark/run-benchmarks.sh -n 100 150 200 --timeout 30
#   performant/benchmark/run-benchmarks.sh --side both --name k3_both_sides
#   performant/benchmark/run-benchmarks.sh --list                  # show available loggers
#
# Env:
#   DRAT_TRIM=/path/to/drat-trim   default <repo>/bin/drat-trim; if missing,
#                                  proofs are measured but not checked
#   BASELINE=<label>               logger the others are compared against
#                                  (default: the first --solver)
#   NO_ARCHIVE=1                   skip the .tar.gz (it leaves out the proofs, which can be huge)
#
# Result (in <common parent of the loggers>/benchmarks/<run>/ unless --out):
#   cnf/  proofs/<logger>/  results.csv  run.json      from random-k-sat.py
#   metrics.csv  summary.csv  comparison.csv  plots/   from visualize-benchmarks.py
#   logs/          console output of every step
#   run_info.txt   command, git commits, versions, timings, verification counts
#   ../<run>.tar.gz                everything except proofs/

set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PERFORMANT="$(cd "$HERE/.." && pwd)"
REPO="$(cd "$PERFORMANT/.." && pwd)"
PYTHON="${PYTHON:-python3}"

make -s -C "$PERFORMANT" all

# --list just prints the loggers.
for a in "$@"; do
    if [[ "$a" == "--list" ]]; then exec "$PYTHON" "$HERE/random-k-sat.py" --list; fi
done

# Use the caller's --name, or make a timestamped one and pass it along.
ARGS=("$@")
RUN=""
for ((i = 0; i < ${#ARGS[@]}; i++)); do
    case "${ARGS[i]}" in
        --name)   RUN="${ARGS[i+1]:-}" ;;
        --name=*) RUN="${ARGS[i]#--name=}" ;;
    esac
done
if [[ -z "$RUN" ]]; then
    RUN="run_$(date +%Y%m%d_%H%M%S)"
    ARGS+=(--name "$RUN")
fi

# drat-trim is optional: without it the run still works, minus proof checking.
DRAT_TRIM="${DRAT_TRIM:-$REPO/bin/drat-trim}"
VERIFY=""   # a string, not an array: empty arrays break bash 3.2 (macOS) under set -u
if [[ -x "$DRAT_TRIM" ]]; then
    export DRAT_TRIM
    VERIFY="--verify"
else
    echo "warning: drat-trim not found at $DRAT_TRIM; proofs will not be checked"
    echo "         (run 'make' at the repo root, or set DRAT_TRIM)"
fi
BASELINE_ARG=""
[[ -n "${BASELINE:-}" ]] && BASELINE_ARG="--baseline $BASELINE"

started=$(date +%s)
TMP_LOG="$(mktemp)"
trap 'rm -f "$TMP_LOG"' EXIT

# ---- 1. generate and solve ---------------------------------------------------
echo "== 1/3 generating formulas and running the loggers =="
solve_status=0
"$PYTHON" "$HERE/random-k-sat.py" "${ARGS[@]}" 2>&1 | tee "$TMP_LOG" || solve_status=$?

RUN_DIR="$(sed -n 's/^run: //p' "$TMP_LOG" | head -1)"
if [[ -z "$RUN_DIR" || ! -f "$RUN_DIR/results.csv" ]]; then
    echo "random-k-sat.py did not produce a run (exit $solve_status)"
    exit 1
fi
solved=$(date +%s)
mkdir -p "$RUN_DIR/logs"
cp "$TMP_LOG" "$RUN_DIR/logs/solve.log"

# ---- 2. measure, verify, compare and plot ------------------------------------
echo
echo "== 2/3 measuring${VERIFY:+ and verifying} proofs, comparing, plotting =="
analyse_status=0
"$PYTHON" "$HERE/visualize-benchmarks.py" "$RUN_DIR" $VERIFY $BASELINE_ARG \
    2>&1 | tee "$RUN_DIR/logs/analyse.log" || analyse_status=$?
analysed=$(date +%s)

# ---- 3. save -----------------------------------------------------------------
echo
echo "== 3/3 saving =="
commit="$(git -C "$REPO" rev-parse --verify -q HEAD 2>/dev/null || echo "no commit")"
dirty=""
if [[ -n "$(git -C "$REPO" status --porcelain --untracked-files=no 2>/dev/null)" ]]; then  # outputs are untracked
    dirty=" (with uncommitted changes)"
fi
drat_commit="unknown"   # only ask git if drat-trim really is a checked-out submodule
if [[ -e "$REPO/external/drat-trim/.git" ]]; then
    drat_commit="$(git -C "$REPO/external/drat-trim" rev-parse --verify -q HEAD 2>/dev/null || echo unknown)"
fi
count() { tr -d ' ' <<< "$1"; }   # macOS wc pads its numbers with spaces

{
    echo "run:            $RUN"
    echo "date:           $(date "+%Y-%m-%dT%H:%M:%S%z")"
    echo "command:        performant/benchmark/run-benchmarks.sh $*"
    echo "solver args:    ${ARGS[*]}"
    echo "git commit:     $commit$dirty"
    if [[ -n "$VERIFY" ]]; then
        echo "drat-trim:      $DRAT_TRIM (submodule commit $drat_commit)"
    else
        echo "drat-trim:      not used"
    fi
    echo "compiler:       $(${CC:-cc} --version 2>&1 | head -1)"
    echo "python:         $("$PYTHON" --version 2>&1)"
    echo "host:           $(uname -srm)"
    echo "solve time:     $((solved - started)) s"
    echo "analysis time:  $((analysed - solved)) s"
    echo
    echo "loggers:"
    "$PYTHON" -c 'import json,sys
for s in json.load(open(sys.argv[1]))["solvers"]: print("  %-22s %s" % (s["label"], s["path"]))' \
        "$RUN_DIR/run.json"
    echo "formulas:       $(count "$(ls "$RUN_DIR/cnf" | wc -l)")"
    echo "proofs:         $(count "$(find "$RUN_DIR/proofs" -name '*.drat' | wc -l)")"
    grep -E '^drat-trim:' "$RUN_DIR/logs/analyse.log" || true
    grep -E '^WARNING' "$RUN_DIR/logs/solve.log" || true
} > "$RUN_DIR/run_info.txt"
cat "$RUN_DIR/run_info.txt"

if [[ -z "${NO_ARCHIVE:-}" ]]; then
    parent="$(dirname "$RUN_DIR")"
    tar -czf "$parent/$RUN.tar.gz" --exclude="$RUN/proofs" -C "$parent" "$RUN"
    echo
    echo "archive: $parent/$RUN.tar.gz ($(du -h "$parent/$RUN.tar.gz" | cut -f1))"
fi
echo "folder:  $RUN_DIR"
echo "plots:   $RUN_DIR/plots/overview.png"

# Non-zero exit if loggers disagreed, the analysis failed, or a proof was rejected.
status=0
if [[ $solve_status -ne 0 ]]; then
    echo "random-k-sat.py exited with $solve_status (loggers disagreed on some formulas?)"
    status=1
fi
if [[ $analyse_status -ne 0 ]]; then
    echo "visualize-benchmarks.py exited with $analyse_status"
    status=1
fi
# A proof drat-trim ran out of time on isn't a rejected proof, and doesn't count here.
if grep -qE '^drat-trim: [0-9]+ verified, [1-9]' "$RUN_DIR/logs/analyse.log"; then
    echo "some proofs did NOT verify; see $RUN_DIR/metrics.csv"
    status=1
fi
exit $status
