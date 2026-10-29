#!/usr/bin/env bash
# Run the DPLL solver on every tests/*.cnf, then check each proof with drat-trim.
#
#   proofs/raw_proofs/<name>.drat    proof exactly as the solver logged it
#   proofs/<name>/log.txt            drat-trim's full output (verdict + stats)
#   proofs/<name>/trimmed.drat       only the lemmas the refutation needs  (-l)
#   proofs/<name>/core.cnf           unsatisfiable core of the input       (-c)
#   proofs/<name>/proof.lrat         LRAT version of the trimmed proof     (-L)
#
# Usage:  ./run_proofs.sh
# Env:    DRAT_TRIM=/path/to/drat-trim   (default: <repo root>/bin/drat-trim)
#         TIME_LIMIT=60                  (seconds per proof)

set -uo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(git -C "$HERE" rev-parse --show-toplevel 2>/dev/null || echo "$HERE")"
DRAT_TRIM="${DRAT_TRIM:-$REPO_ROOT/bin/drat-trim}"
TIME_LIMIT="${TIME_LIMIT:-60}"

TESTS="$HERE/tests"
RAW="$HERE/proofs/raw_proofs"
OUT="$HERE/proofs"

if [[ ! -x "$DRAT_TRIM" ]]; then
    echo "drat-trim not found at $DRAT_TRIM"
    echo "Build it with 'make' at the repo root, or set DRAT_TRIM=/path/to/drat-trim"
    exit 1
fi

# Start from a clean slate so stale proofs from deleted tests don't linger.
rm -rf "$OUT"
mkdir -p "$RAW" "$OUT"

echo "== Solving =="
python3 "$HERE/dpll.py" "$RAW" || { echo "solver failed"; exit 1; }

echo
echo "== Checking with drat-trim =="
verified=0
failed=0
for proof in "$RAW"/*.drat; do
    [[ -e "$proof" ]] || { echo "no proofs produced (all tests SAT?)"; exit 0; }
    name="$(basename "$proof" .drat)"
    dir="$OUT/$name"
    mkdir -p "$dir"

    "$DRAT_TRIM" "$TESTS/$name.cnf" "$proof" \
        -t "$TIME_LIMIT" \
        -l "$dir/trimmed.drat" \
        -c "$dir/core.cnf" \
        -L "$dir/proof.lrat" \
        2>&1 | tr -d '\r' > "$dir/log.txt"
    # drat-trim's exit code (pipefail is on, and tr won't fail). The tr strips
    # the carriage returns drat-trim puts before lines such as "s VERIFIED".
    status=$?

    # Trust a proof only if the exit code is 0 AND the verdict line says VERIFIED.
    if [[ $status -eq 0 ]] && grep -aq '^s VERIFIED' "$dir/log.txt"; then
        raw_n=$(grep -cv '^d ' "$proof")
        trim_n=$(grep -cv '^d ' "$dir/trimmed.drat")
        printf '  %-22s VERIFIED   (%d lemmas -> %d after trimming)\n' "$name" "$raw_n" "$trim_n"
        verified=$((verified + 1))
    else
        verdict="$(grep -a '^s ' "$dir/log.txt" | tail -1)"
        printf '  %-22s FAILED     (exit %d, %s) see %s\n' \
            "$name" "$status" "${verdict:-no verdict}" "${dir#$HERE/}/log.txt"
        failed=$((failed + 1))
    fi
done

echo
echo "$verified verified, $failed failed"
[[ $failed -eq 0 ]]