#!/usr/bin/env bash
# Benchmark one or more DPLL loggers on random k-SAT, analyse and plot the
# results, and save everything from the run in one folder plus an archive.
#
# Usage:
#   benchmark/run-benchmarks.sh [--scale] [random-k-sat.py options]
#
# Proofs are checked as they're written (random-k-sat.py --verify, when both checkers are
# found), then deleted, so a run only needs room for the proofs in flight. random-k-sat.py
# options for this:
#   --check-timeout S   seconds per proof check (default 60)
#   --keep-proofs       keep proofs/ (deleted by default; they can be regenerated from cnf/)
#   --keep-trimmed      keep trimmed-proofs/ (about as large as the proofs)
#
# Examples:
#   benchmark/run-benchmarks.sh                         # C up-fld and up-fld-hbr solvers, k = 3
#   benchmark/run-benchmarks.sh -k 3 4 5                # several clause widths
#   benchmark/run-benchmarks.sh --families up-fld       # without hyper binary resolution only
#   benchmark/run-benchmarks.sh --families up up-fld    # also plain unit propagation (slow)
#   benchmark/run-benchmarks.sh --impl python -k 3 -n 20 30
#   benchmark/run-benchmarks.sh --solver failed-paths-up-fld --solver resolution-refutation-up-fld
#   benchmark/run-benchmarks.sh --list                  # show available loggers
#   benchmark/run-benchmarks.sh --scale                 # up-fld-hbr, n = 350, 3 ratios, 3 formulas each
#   benchmark/run-benchmarks.sh --scale --families up-fld up-fld-hbr
#
# The C solvers, drat-trim and lrat-trim are built first (make), so the run uses the current code.
#
# Proofs are checked, and the check timed, by the checker for their format: DRAT proofs (failed
# paths) with drat-trim, LRAT proofs (resolution refutation, up-fld and up-fld-hbr) with lrat-trim.
#
# Env:
#   DRAT_TRIM=/path/to/drat-trim   default <repo>/bin/drat-trim
#   LRAT_TRIM=/path/to/lrat-trim   default <repo>/bin/lrat-trim; if either is
#                                  missing, proofs are measured but not checked
#   NO_ARCHIVE=1                   skip the .tar.gz
#
# Result (in performant/no-lookahead/benchmarks/<run>/ for the C solvers, unless --out):
#   cnf/  results.csv  run.json                        from random-k-sat.py (results.csv has
#                                                      each proof's size and check)
#   metrics.csv  summary.csv  plots/                   from visualize-benchmarks.py
#   proofs/<logger>/           with --keep-proofs: each UNSAT proof, <formula>.drat or .lrat
#   trimmed-proofs/<logger>/   with --keep-trimmed: each verified proof as its checker trimmed it
#   logs/          console output of every step
#   run_info.txt   command, git commits, versions, timings, verification counts
#   ../<run>.tar.gz            everything but proofs/ and trimmed-proofs/

set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(cd "$HERE/.." && pwd)"
PYTHON="${PYTHON:-python3}"

# --list just prints the loggers.
for a in "$@"; do
    if [[ "$a" == "--list" ]]; then exec "$PYTHON" "$HERE/random-k-sat.py" --list; fi
done

# --scale: the up-fld-hbr solvers (failed paths, resolution refutation) on large formulas, n = 350:
# the k = 3 sweep of the UNSAT side at 3 ratios (3x, sqrt(3)x and 1x the threshold: 12.8, 7.39,
# 4.27), 3 formulas each.
# The solve timeout and proof limit are raised for the hardest formulas (up to about 4 GB of
# proof each); each proof check gets the default minute. The preset comes first, so options given
# with it override it (argparse keeps the last value), e.g. --scale --steps 5 --per-ratio 2.
SCALE_ARGS=(-n 350 --steps 3 --per-ratio 3 --side unsat --timeout 3600 --max-proof-mb 5000
            --families up-fld-hbr)
COMMAND="$*"    # as given; the loop below consumes the arguments
ARGS=()         # for random-k-sat.py
SCALE=""
for a in "$@"; do
    if [[ "$a" == "--scale" ]]; then SCALE=1; else ARGS+=("$a"); fi
done
# The + form: empty arrays break bash 3.2 (macOS) under set -u.
if [[ -n "$SCALE" ]]; then
    ARGS=("${SCALE_ARGS[@]}" ${ARGS[@]+"${ARGS[@]}"})
fi

# Use the caller's --name, or make a timestamped one and pass it along.
RUN=""
for ((i = 0; i < ${#ARGS[@]}; i++)); do
    case "${ARGS[i]}" in
        --name)   RUN="${ARGS[i+1]:-}" ;;
        --name=*) RUN="${ARGS[i]#--name=}" ;;
    esac
done
if [[ -z "$RUN" ]]; then
    RUN="$([[ -n "$SCALE" ]] && echo scale || echo run)_$(date +%Y%m%d_%H%M%S)"
    ARGS+=(--name "$RUN")
fi

# Build the C solvers, drat-trim and lrat-trim, so the run measures the current code.
if command -v make > /dev/null; then
    make -s -C "$REPO" > /dev/null 2>&1 || echo "warning: could not build drat-trim / lrat-trim (make at the repo root)"
    if ! make -s -C "$REPO/performant" all; then
        echo "building the C solvers failed (make -C performant)"
        exit 1
    fi
fi

# The checkers are optional: without them the run still works, minus proof checking.
DRAT_TRIM="${DRAT_TRIM:-$REPO/bin/drat-trim}"
LRAT_TRIM="${LRAT_TRIM:-$REPO/bin/lrat-trim}"
VERIFY=""   # a string, not an array: empty arrays break bash 3.2 (macOS) under set -u
if [[ -x "$DRAT_TRIM" && -x "$LRAT_TRIM" ]]; then
    export DRAT_TRIM LRAT_TRIM
    VERIFY="--verify"
else
    for tool in "$DRAT_TRIM" "$LRAT_TRIM"; do
        [[ -x "$tool" ]] || echo "warning: $(basename "$tool") not found at $tool; proofs will not be checked"
    done
    echo "         (run 'make' at the repo root, or set DRAT_TRIM / LRAT_TRIM)"
fi

started=$(date +%s)
TMP_LOG="$(mktemp)"
trap 'rm -f "$TMP_LOG"' EXIT

# ---- 1. generate and solve ---------------------------------------------------
echo "== 1/3 generating formulas, running the loggers${VERIFY:+ and checking their proofs} =="
solve_status=0
# random-k-sat.py writes the log itself (--log), not through tee: its progress bar and
# output lines then reach the terminal in order, and the bar stays out of the log.
"$PYTHON" "$HERE/random-k-sat.py" "${ARGS[@]}" $VERIFY --log "$TMP_LOG" || solve_status=$?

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
echo "== 2/3 analysing and plotting =="
analyse_status=0
# The proofs were checked while solving (step 1), and the results are in results.csv.
"$PYTHON" "$HERE/visualize-benchmarks.py" "$RUN_DIR" \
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
lrat_commit="unknown"
if [[ -e "$REPO/external/lrat-trim/.git" ]]; then
    lrat_commit="$(git -C "$REPO/external/lrat-trim" rev-parse --verify -q HEAD 2>/dev/null || echo unknown)"
fi
count() { tr -d ' ' <<< "$1"; }   # macOS wc pads its numbers with spaces

{
    echo "run:            $RUN"
    echo "date:           $(date "+%Y-%m-%dT%H:%M:%S%z")"
    echo "command:        benchmark/run-benchmarks.sh $COMMAND"
    echo "solver args:    ${ARGS[*]}"
    echo "git commit:     $commit$dirty"
    if [[ -n "$VERIFY" ]]; then
        echo "drat-trim:      $DRAT_TRIM (submodule commit $drat_commit)"
        echo "lrat-trim:      $LRAT_TRIM (submodule commit $lrat_commit)"
    else
        echo "checkers:       not used"
    fi
    echo "compiler:       $(${CC:-cc} --version 2>/dev/null | head -1)"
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
    if [[ -d "$RUN_DIR/proofs" ]]; then
        echo "proofs kept:    $(count "$(find "$RUN_DIR/proofs" -name '*.drat' | wc -l)") DRAT," \
             "$(count "$(find "$RUN_DIR/proofs" -name '*.lrat' | wc -l)") LRAT"
    fi
    if [[ -d "$RUN_DIR/trimmed-proofs" ]]; then
        echo "trimmed proofs: $(count "$(find "$RUN_DIR/trimmed-proofs" -name '*.drat' | wc -l)") DRAT," \
             "$(count "$(find "$RUN_DIR/trimmed-proofs" -name '*.lrat' | wc -l)") LRAT"
    fi
    grep -E '^(proof checks|  drat-trim|  lrat-trim):' "$RUN_DIR/logs/analyse.log" || true
    grep -E '^WARNING' "$RUN_DIR/logs/solve.log" || true
} > "$RUN_DIR/run_info.txt"
cat "$RUN_DIR/run_info.txt"

if [[ -z "${NO_ARCHIVE:-}" ]]; then
    parent="$(dirname "$RUN_DIR")"
    # Without the proofs: they can be regenerated from cnf/ (the solvers are deterministic),
    # and they'd make the archive GBs.
    tar -czf "$parent/$RUN.tar.gz" -C "$parent" --exclude "$RUN/proofs" --exclude "$RUN/trimmed-proofs" "$RUN"
    echo
    echo "archive: $parent/$RUN.tar.gz ($(du -h "$parent/$RUN.tar.gz" | cut -f1))"
fi
echo "folder:  $RUN_DIR"
echo "plots:   $RUN_DIR/plots/overview.png"

# Non-zero exit if loggers disagreed, the analysis failed, or a proof was rejected.
status=0
if [[ $solve_status -ne 0 ]]; then
    case $solve_status in
        2) echo "random-k-sat.py exited with 2: loggers disagreed on some formulas" ;;
        3) echo "random-k-sat.py exited with 3: it stopped early, low on disk space" ;;
        *) echo "random-k-sat.py exited with $solve_status" ;;
    esac
    status=1
fi
if [[ $analyse_status -ne 0 ]]; then
    echo "visualize-benchmarks.py exited with $analyse_status"
    status=1
fi
if grep -qE '^proof checks: [0-9]+ verified, [1-9]' "$RUN_DIR/logs/analyse.log"; then
    echo "some proofs did NOT verify; see $RUN_DIR/metrics.csv"
    status=1
fi
exit $status
