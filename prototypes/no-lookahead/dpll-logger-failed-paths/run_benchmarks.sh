#!/usr/bin/env bash
# Generate random k-SAT instances, solve them, analyse the results, and save
# everything from the run into one folder plus a compressed archive.
#
# Usage:
#   ./run_benchmarks.sh [random-k-sat.py options]
#
# Examples:
#   ./run_benchmarks.sh
#   ./run_benchmarks.sh -k 3 -n 40 60 80 100 --per-ratio 20 --timeout 30
#   ./run_benchmarks.sh --side both --name k3_both_sides
#
# Env:
#   DRAT_TRIM=/path/to/drat-trim   default <repo root>/bin/drat-trim; if it is
#                                  missing, proofs are measured but not checked
#   NO_ARCHIVE=1                   skip the .tar.gz
#
# Result:
#   benchmarks/<run>/cnf/            generated formulas
#   benchmarks/<run>/raw_proofs/     DRAT proofs for the UNSAT formulas
#   benchmarks/<run>/results.csv     solver outcome per formula
#   benchmarks/<run>/metrics.csv     proof statistics (+ drat-trim results)
#   benchmarks/<run>/summary.csv     medians and rates per (n, m)
#   benchmarks/<run>/plots/          charts
#   benchmarks/<run>/logs/           console output of every step
#   benchmarks/<run>/run_info.txt    command, git commit, versions, timings
#   benchmarks/<run>.tar.gz          all of the above in one file

set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(git -C "$HERE" rev-parse --show-toplevel 2>/dev/null || echo "$HERE")"
BENCH_DIR="$HERE/benchmarks"

# Use the --name the caller gave, or make a timestamped one and pass it along.
ARGS=("$@")
RUN=""
for ((i = 0; i < ${#ARGS[@]}; i++)); do
    case "${ARGS[i]}" in
        --name)   RUN="${ARGS[i+1]:-}" ;;
        --name=*) RUN="${ARGS[i]#--name=}" ;;
        --out|--out=*) echo "--out is not supported here; runs always go to $BENCH_DIR"; exit 1 ;;
    esac
done
if [[ -z "$RUN" ]]; then
    RUN="run_$(date +%Y%m%d_%H%M%S)"
    ARGS+=(--name "$RUN")
fi
RUN_DIR="$BENCH_DIR/$RUN"

if [[ -e "$RUN_DIR" ]]; then
    echo "$RUN_DIR already exists; pick another --name"
    exit 1
fi

# Find drat-trim; without it the run still works, just without proof checking.
DRAT_TRIM="${DRAT_TRIM:-$REPO_ROOT/bin/drat-trim}"
VERIFY=""   # a plain string, not an array: empty arrays break bash 3.2 (macOS) under set -u
if [[ -x "$DRAT_TRIM" ]]; then
    export DRAT_TRIM
    VERIFY="--verify"
else
    echo "warning: drat-trim not found at $DRAT_TRIM; proofs will not be checked"
    echo "         (build it with 'make' at the repo root, or set DRAT_TRIM)"
fi

started=$(date +%s)
mkdir -p "$BENCH_DIR"

# ---- 1. generate and solve ---------------------------------------------------
echo "== 1/3 generating and solving: $RUN =="
python3 "$HERE/random-k-sat.py" --out "$BENCH_DIR" "${ARGS[@]}" \
    2>&1 | tee "$BENCH_DIR/.$RUN.solve.log"
solved=$(date +%s)

mkdir -p "$RUN_DIR/logs"
mv "$BENCH_DIR/.$RUN.solve.log" "$RUN_DIR/logs/solve.log"

# ---- 2. measure, verify and plot ---------------------------------------------
echo
echo "== 2/3 measuring${VERIFY:+ and verifying} proofs, plotting =="
python3 "$HERE/visualize-benchmarks.py" "$RUN_DIR" $VERIFY \
    2>&1 | tee "$RUN_DIR/logs/analyse.log"
analysed=$(date +%s)

# ---- 3. save -----------------------------------------------------------------
echo
echo "== 3/3 saving =="
commit="$(git -C "$HERE" rev-parse HEAD 2>/dev/null || echo "not a git repo")"
dirty=""
if git -C "$HERE" rev-parse --git-dir >/dev/null 2>&1 && \
   [[ -n "$(git -C "$HERE" status --porcelain -- . 2>/dev/null)" ]]; then
    dirty=" (with uncommitted changes)"
fi
drat_commit="$(git -C "$REPO_ROOT/external/drat-trim" rev-parse HEAD 2>/dev/null || echo "unknown")"

{
    echo "run:            $RUN"
    echo "date:           $(date "+%Y-%m-%dT%H:%M:%S%z")"
    echo "command:        ./run_benchmarks.sh $*"
    echo "solver args:    ${ARGS[*]}"
    echo "git commit:     $commit$dirty"
    if [[ -n "$VERIFY" ]]; then
        echo "drat-trim:      $DRAT_TRIM (submodule commit $drat_commit)"
    else
        echo "drat-trim:      not used"
    fi
    echo "python:         $(python3 --version 2>&1)"
    echo "host:           $(uname -srm)"
    echo "solve time:     $((solved - started)) s"
    echo "analysis time:  $((analysed - solved)) s"
    echo
    echo "formulas:       $(($(wc -l < "$RUN_DIR/results.csv") - 1))"
    echo "UNSAT proofs:   $(find "$RUN_DIR/raw_proofs" -name '*.drat' | wc -l)"
    grep -E '^drat-trim:' "$RUN_DIR/logs/analyse.log" || true
} > "$RUN_DIR/run_info.txt"
cat "$RUN_DIR/run_info.txt"

if [[ -z "${NO_ARCHIVE:-}" ]]; then
    tar -czf "$BENCH_DIR/$RUN.tar.gz" -C "$BENCH_DIR" "$RUN"
    echo
    echo "archive: $BENCH_DIR/$RUN.tar.gz ($(du -h "$BENCH_DIR/$RUN.tar.gz" | cut -f1))"
fi
echo "folder:  $RUN_DIR"
echo "plots:   $RUN_DIR/plots/overview.png"

# Exit non-zero if any proof failed to verify, so this can gate CI.
if grep -qE '^drat-trim: [0-9]+ verified, [1-9]' "$RUN_DIR/logs/analyse.log"; then
    echo "some proofs did NOT verify; see $RUN_DIR/metrics.csv"
    exit 1
fi