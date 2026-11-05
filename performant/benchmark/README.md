# Benchmarks for the C solvers

Modelled on `benchmark/`: the same formulas (for the same `--seed` and sizes), the same sweep toward
the threshold, and the same analysis, plus the size of each search tree next to the lemmas logged.

```bash
make                                                     # build bin/drat-trim (repo root)
performant/benchmark/run-benchmarks.sh --list            # solvers found under performant/
performant/benchmark/run-benchmarks.sh                   # all solvers, n = 40 60 80
performant/benchmark/run-benchmarks.sh --solver failed-paths-up --solver failed-paths-up-fld -n 100 150 200
```

`run-benchmarks.sh` builds the solvers first if needed.

| Script | Does |
|---|---|
| `random-k-sat.py` | generates formulas, sweeps the clause/variable ratio toward the threshold, runs each solver, records `results.csv` |
| `visualize-benchmarks.py` | proof statistics, drat-trim verification, paired comparisons, plots |
| `run-benchmarks.sh` | runs both, then saves logs, `run_info.txt` and a `.tar.gz` (without the proofs) |

Runs go to `performant/no-lookahead/benchmarks/<run>/`, which git ignores. Use `--out` to choose another location.

To compare with a Python prototype, name it by path; it won't have tree statistics:
`--solver py=prototypes/no-lookahead/up/dpll-logger-failed-paths-up`

## Tree size against lemmas

Every C solver reports its tree, and each row of `results.csv` has:

| Column | Meaning |
|---|---|
| `tree_nodes` | calls of `search()`: the size of the DPLL tree |
| `tree_inner_nodes` | nodes that picked a variable and branched |
| `tree_leaves` | conflicts, plus 1 if SAT |
| `logged_lemmas` | lemmas written to the proof |
| `lemmas_per_branch` | `logged_lemmas / tree_inner_nodes`: do we log at every branch? |
| `lemmas_per_node` | `logged_lemmas / tree_nodes` |
| `failed_literals`, `probes` | what lookahead found and tried (0 without it) |
| `propagations` | literals propagated (0 without unit propagation) |

On an UNSAT formula the tree is a full binary tree, so `tree_nodes = 2 * inner + 1`. What to expect:

| Solver | `logged_lemmas` on UNSAT | `lemmas_per_branch` |
|---|---|---|
| failed paths | `inner + 1`: one per first child, plus the root | just above 1 |
| failed paths with lookahead | `inner + 1 + failed_literals` | above 1, by the failed literals per branch |
| resolution refutation | `2 * (leaves kept) - 1`; discarded subtrees write nothing | anywhere below 2, or above with lookahead |

`lemmas_per_branch` is over UNSAT formulas only, since a SAT run stops part way through its tree and
resolution refutation writes nothing for it.

The plots for this are `tree_size`, `lemmas_per_branch` and `tree_vs_lemmas` (one dot per formula,
against a line for one lemma per branch). The console and `metrics.csv` show the same numbers.

## Limits

C writes proofs fast enough to fill a disk within the default timeout, so:

| Option | Default | Effect |
|---|---|---|
| `--timeout` | 10 s | status `TIMEOUT` |
| `--max-proof-mb` | 1024 | status `PROOF_LIMIT`; the proof is deleted, and it counts toward dropping the solver like a timeout |
| `--max-disk-gb` | 40 | stops the sweep; what ran so far is still analysed |

Near a solver's limits, its hardest formulas drop out, so medians only cover the formulas it finished.
Check the timeout counts in `summary.csv` before comparing solvers there.

`drat-trim` has a time limit too (`--check-timeout`, 60 s). A proof that runs out of checking time is
counted apart: it's neither verified nor rejected, and doesn't make `run-benchmarks.sh` fail.

## Analysing a run again

```bash
python3 performant/benchmark/visualize-benchmarks.py <run>                      # all solvers
python3 performant/benchmark/visualize-benchmarks.py <run> --verify             # + drat-trim
python3 performant/benchmark/visualize-benchmarks.py <run> --baseline failed-paths-up
python3 performant/benchmark/visualize-benchmarks.py <run> --solvers failed-paths-up failed-paths-up-fld
```

`--solvers` analyses a subset and writes to `<run>/subsets/<a>+<b>/`, so the full analysis is never overwritten.
`comparison.csv` and the `relative_*` plots pair each solver with the baseline on formulas both proved UNSAT, using the
geometric mean of per-formula ratios (below 1 means smaller than the baseline). The baseline is the first solver unless
`--baseline` is given.
