# Benchmarks

Compare DPLL loggers on random k-SAT formulas. Every logger is run on the same
formulas, so proofs can be compared formula by formula.

```bash
make                                              # build bin/drat-trim (repo root)
benchmark/run-benchmarks.sh --list                # loggers found under prototypes/
benchmark/run-benchmarks.sh                       # all loggers, default sweep
benchmark/run-benchmarks.sh --solver failed-paths --solver first-uip -n 40 60 80
```

| Script | Does |
|---|---|
| `random-k-sat.py` | generates formulas, sweeps the clause/variable ratio toward the threshold, runs each logger, records `results.csv` |
| `visualize-benchmarks.py` | proof statistics, drat-trim verification, paired comparisons, plots |
| `run-benchmarks.sh` | runs both, then saves logs, `run_info.txt` and a `.tar.gz` |

Runs go to `<common parent of the loggers>/benchmarks/<run>/`. Use
`--out` to choose another location.

## The logger interface

A logger is a folder under `prototypes/<family>/` (or one level deeper, e.g.
`prototypes/no-lookahead/up/`) containing **either**
`dpll.py` (run with `python3`) **or** an executable named `solve`. It is called as

```
<entry point> FORMULA.cnf PROOF.drat
```

and must print, in SAT competition format:

| Output | When |
|---|---|
| `s UNSATISFIABLE` | UNSAT; `PROOF.drat` holds a DRAT refutation ending in the empty clause |
| `s SATISFIABLE` and `v ... 0` lines | SAT; the model is checked against the formula |
| `c solve-time <seconds>` | optional; solving time excluding startup (otherwise wall time is used) |
| `c skipped-resolution-rate <fraction>` | optional; share of inner search nodes whose refutation reused a child's instead of creating a new proof node (always 0 for failed paths) |

Exit codes 10 (SAT) and 20 (UNSAT) are conventional but not required. A proof
written for a SAT formula is counted (as search effort) and then deleted.

Labels are the folder name without the `dpll-logger-` prefix. If two families
have a logger with the same name, the family is added (`lookahead/first-uip`).
Give your own label with `--solver label=path`.

## Analysing a run again

```bash
python3 benchmark/visualize-benchmarks.py <run>                      # all loggers
python3 benchmark/visualize-benchmarks.py <run> --verify             # + drat-trim
python3 benchmark/visualize-benchmarks.py <run> --baseline first-uip
python3 benchmark/visualize-benchmarks.py <run> --solvers failed-paths first-uip
```

`--solvers` analyses a subset and writes to `<run>/subsets/<a>+<b>/`, so the
full analysis is never overwritten.

## Reading the comparisons

`comparison.csv` and the `relative_*` plots pair each logger with the baseline
on formulas both proved UNSAT. For each metric they give the geometric mean of
the per-formula ratios (below 1 means smaller than the baseline) and
wins / ties / losses. The `scatter_*` plots show the same pairs as one dot per
formula; dots below the diagonal are formulas where that logger's proof is shorter.

Medians and ratios cover finished formulas only. Near a logger's "too hard"
point its hardest formulas time out and drop out, so check the timeout counts
in `summary.csv` before comparing loggers there.
