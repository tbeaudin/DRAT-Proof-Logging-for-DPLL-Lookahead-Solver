#!/usr/bin/env bash
# Solve every test in tests/ with this logger and check each proof with drat-trim.
#
# Each test lives in its own folder; this script fills in its proofs/ subfolder:
#
#   tests/<name>/<name>.cnf               the formula (input)
#   tests/<name>/proofs/solver.log        solver output (s/v/c lines)
#   tests/<name>/proofs/raw.drat          proof exactly as the solver logged it
#   tests/<name>/proofs/trimmed.drat      only the lemmas drat-trim needed   (-l)
#   tests/<name>/proofs/trimmed.lrat      LRAT version of the trimmed proof  (-L)
#   tests/<name>/proofs/core.cnf          unsatisfiable core of the input    (-c)
#   tests/<name>/proofs/drat-trim.log     drat-trim's verdict and statistics
#
# SAT tests keep only solver.log. The script is the same for every logger:
# it runs the solver entry point next to it (dpll.py), so copy it as is.
#
# Usage:  ./run-tests.sh [test name ...]        (default: all tests)
# Env:    DRAT_TRIM=/path/to/drat-trim          (default: <repo root>/bin/drat-trim)
#         TIME_LIMIT=60                         (seconds per drat-trim check)

set -uo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SOLVER="${SOLVER:-$HERE/dpll.py}"
TIME_LIMIT="${TIME_LIMIT:-60}"

find_repo_root() {
    git -C "$HERE" rev-parse --show-toplevel 2>/dev/null && return
    local d="$HERE"
    while [[ "$d" != "/" ]]; do
        [[ -d "$d/external/drat-trim" ]] && { echo "$d"; return; }
        d="$(dirname "$d")"
    done
    echo "$HERE"
}
DRAT_TRIM="${DRAT_TRIM:-$(find_repo_root)/bin/drat-trim}"

if [[ ! -x "$DRAT_TRIM" ]]; then
    echo "drat-trim not found at $DRAT_TRIM"
    echo "Build it with 'make' at the repo root, or set DRAT_TRIM=/path/to/drat-trim"
    exit 1
fi
run_solver() {  # .py files run with python3, anything else must be executable
    if [[ "$SOLVER" == *.py ]]; then python3 "$SOLVER" "$@"; else "$SOLVER" "$@"; fi
}

if [[ $# -gt 0 ]]; then
    tests=("$@")
else
    tests=()
    for d in "$HERE"/tests/*/; do tests+=("$(basename "$d")"); done
fi

echo "logger: $(basename "$HERE")"
printf '  %-22s %-7s %s\n' "test" "result" "proof"
verified=0; failed=0; sat=0
for name in "${tests[@]}"; do
    dir="$HERE/tests/$name"
    cnf="$dir/$name.cnf"
    if [[ ! -f "$cnf" ]]; then
        printf '  %-22s missing %s\n' "$name" "${cnf#$HERE/}"
        failed=$((failed + 1)); continue
    fi
    out="$dir/proofs"
    rm -rf "$out"; mkdir -p "$out"

    run_solver "$cnf" "$out/raw.drat" > "$out/solver.log" 2>&1
    verdict="$(grep -m1 '^s ' "$out/solver.log")"

    if [[ "$verdict" == "s SATISFIABLE" ]]; then
        rm -f "$out/raw.drat"   # failed branches only; not a refutation
        printf '  %-22s %-7s %s\n' "$name" "SAT" "-"
        sat=$((sat + 1)); continue
    fi
    if [[ "$verdict" != "s UNSATISFIABLE" ]]; then
        printf '  %-22s %-7s %s\n' "$name" "ERROR" "solver gave no answer; see ${out#$HERE/}/solver.log"
        failed=$((failed + 1)); continue
    fi

    # drat-trim prints "\rs VERIFIED"; strip the carriage returns. With pipefail
    # the status is drat-trim's (139 if it crashes on a bad proof).
    "$DRAT_TRIM" "$cnf" "$out/raw.drat" -t "$TIME_LIMIT" \
        -l "$out/trimmed.drat" -L "$out/trimmed.lrat" -c "$out/core.cnf" \
        2>&1 | tr -d '\r' > "$out/drat-trim.log"
    status=$?

    if [[ $status -eq 0 ]] && grep -q '^s VERIFIED' "$out/drat-trim.log"; then
        raw_n=$(grep -cv '^d ' "$out/raw.drat")
        trim_n=$(grep -cv '^d ' "$out/trimmed.drat")
        printf '  %-22s %-7s %s\n' "$name" "UNSAT" "VERIFIED ($raw_n lemmas -> $trim_n trimmed)"
        verified=$((verified + 1))
    else
        v="$(grep '^s ' "$out/drat-trim.log" | tail -1)"
        printf '  %-22s %-7s %s\n' "$name" "UNSAT" \
            "FAILED (exit $status, ${v:-no verdict}); see ${out#$HERE/}/drat-trim.log"
        failed=$((failed + 1))
    fi
done

echo
echo "$verified verified, $sat SAT, $failed failed"
[[ $failed -eq 0 ]]
