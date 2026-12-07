# Benchmarks

Compare DPLL loggers on random k-SAT formulas. Every logger is run on the same
formulas, so proofs can be compared formula by formula.

```bash
benchmark/run-benchmarks.sh                       # C up-fld and up-fld-hbr solvers, k = 3, verified with drat-trim / lrat-trim
benchmark/run-benchmarks.sh --families up-fld     # without hyper binary resolution only
benchmark/run-benchmarks.sh -k 3 4 5               # several clause widths
benchmark/run-benchmarks.sh --families up up-fld  # also plain unit propagation (slow)
benchmark/run-benchmarks.sh --impl python -k 3 -n 20 30
benchmark/run-benchmarks.sh --solver failed-paths-up-fld --solver resolution-refutation-up-fld
benchmark/run-benchmarks.sh --list                # loggers found
benchmark/run-benchmarks.sh --scale               # up-fld-hbr, n = 350, 3 ratios, 3 formulas each (see below)
```

`run-benchmarks.sh` builds drat-trim, lrat-trim and the C solvers (`make`) first, so a run
always measures the current code.

The default runs the `up-fld` and `up-fld-hbr` families' loggers: in each, failed paths,
which writes a DRAT proof, and resolution refutation, which writes an LRAT proof. Each proof
is checked, and the check timed, by the checker for its format: drat-trim for DRAT,
lrat-trim for LRAT.

### Disk space

Each proof is checked as soon as it's written, in the same worker as its solve (so never
alongside it), and then deleted: its size and the check's results go into `results.csv`. So a
run only needs room for the proofs in flight (`--jobs` of them, one by default), not for all of
them: at n = 350 a single proof can take 4 GB.

- `--keep-proofs` keeps `proofs/<logger>/<formula>.drat` / `.lrat`, and `--keep-trimmed` each
  verified proof as its checker trimmed it, in `trimmed-proofs/` (about as large as the proof).
- Before each batch of formulas, `random-k-sat.py` checks for `--jobs` x `--max-proof-mb` of free
  space (twice that with `--keep-trimmed`), plus 1 GB. If it's not there, it stops early with
  what it has (exit 3), and `run-benchmarks.sh` still analyses and saves that.
- The archive (`.tar.gz`) leaves out `proofs/` and `trimmed-proofs/`: the solvers are
  deterministic, so every proof can be regenerated from `cnf/`.

While formulas are being solved, a progress bar on the terminal shows the
current sweep (k, n, side), ratio, logger and formula, and the elapsed time:

```
[########----------------]  33%  sweep 2/6 (k=3 n=100 unsat)  ratio 4/10  resolution-refutation-up 6/10  0:02:13
```

It is drawn on the terminal only, so `logs/solve.log` holds just the result lines.

| Script | Does |
|---|---|
| `random-k-sat.py` | generates formulas, sweeps the clause/variable ratio toward the threshold for each k and n, runs each logger, checks each proof (`--verify`), records `results.csv` |
| `visualize-benchmarks.py` | summary, plots; checks kept proofs again (`--verify`) |
| `checkers.py` | the drat-trim and lrat-trim calls both use |
| `run-benchmarks.sh` | builds, runs both, then saves logs, `run_info.txt` and a `.tar.gz` |

Runs go to `performant/no-lookahead/benchmarks/<run>/` for the C solvers, whichever
families run (`prototypes/no-lookahead/benchmarks/` for the Python prototypes). Use
`--out` to choose another location.

## Which loggers

| Option | Runs |
|---|---|
| default (`--impl c`) | the C solvers in `performant/` of the `up-fld` (failed literal detection) and `up-fld-hbr` (the same plus hyper binary resolution) families: in each, failed paths (DRAT) and resolution refutation (LRAT) |
| `--impl python` | the Python prototypes in `prototypes/`, same families |
| `--impl both` | both; the prototypes are labelled `py-<name>` |
| `--families F ...` | the families to run: `up-fld` and `up-fld-hbr` (default), `up`, `no-up`, or `all`. `up` and `no-up` are left out by default because they are too slow at the default sizes |
| `--solver NAME` | only the named loggers (repeatable). A named logger always runs, whatever its family |

## What is measured

| Metric | Over | Source |
|---|---|---|
| solve time | SAT and UNSAT | `c solve-time` |
| wall time | SAT and UNSAT | the whole process: startup, parsing, writing the proof |
| search tree nodes | SAT and UNSAT | `c tree-nodes` (C solvers) |
| failed literals | SAT and UNSAT | `c failed-literals` (C solvers; 0 without failed literal detection) |
| HBR clauses | SAT and UNSAT | `c hbr-clauses`: clauses learned by hyper binary resolution (C solvers; 0 outside `up-fld-hbr`, and not plotted then) |
| skipped resolution rate | SAT and UNSAT | `c skipped-resolution-rate`: share of inner nodes whose refutation reused a child's instead of a new resolvent (resolution loggers; failed paths prints a placeholder 0 and isn't plotted) |
| lemmas logged | UNSAT | the proof (or `c logged-lemmas`) |
| proof size in literals | UNSAT | the proof (or `c proof-literals`); in LRAT, a lemma's literals, not its hints |
| core lemmas | UNSAT | the checker: lemmas the checked proof needs |
| lemmas removed | UNSAT | lemmas logged − core lemmas |
| share removed | UNSAT | % of logged lemmas the checker removed (lemmas removed / lemmas logged); also `plots/removed_share_overall.png`, one panel per n: per logger over the formulas verified for every logger at that n (printed, and in `removed_by_n.csv`) |
| checking time | UNSAT | wall time of the check: drat-trim for a DRAT proof, lrat-trim for an LRAT proof (the `checker` column of `metrics.csv`) |

The C solvers print their counts when `DPLL_STATS=1` is set, and the benchmark
sets it. The Python prototypes don't report tree nodes or failed literals, so
those columns are empty for them.

Every metric is plotted in `plots/<metric>.png`: one row of panels per k, one
panel per n, one line per logger, with the median at each clause/variable ratio.
Also `phase_transition.png` (P(UNSAT) per k and n), `cactus.png` (formulas
solved within a time limit, per k) and `overview.png` (the headline metrics at
the largest n of each k).

## Sizes, timeouts and dropping out

By default k = 3 (`-k 3 4 5` for several), swept at n = 50 100 150 200 250 (`-n`). Larger
n quickly gets too hard for some loggers, which then drop out:

- A logger drops out of a (k, n) sweep at the first ratio where more than
  `--max-timeout-frac` of its runs time out (`--timeout`, 10 s by default).
- If that happens already at the easiest ratio, it also skips every larger n
  for that k, since those are only harder.
- A run whose proof grows past `--max-proof-mb` (500 MB) is stopped and counted
  as a timeout (status `PROOF_LIMIT`): the C solvers write proofs fast enough to
  fill a disk well within the timeout. The limit is exact (`ulimit -f`, whose
  block size `/bin/sh` is asked for: macOS's counts 1 KB, not 512 bytes).

### Large formulas (`--scale`)

`run-benchmarks.sh --scale` runs the `up-fld-hbr` loggers (failed paths and resolution
refutation) on large formulas: n = 350, over the k = 3 sweep of the UNSAT side at 3 ratios (3x,
√3x and 1x the threshold: 12.8, 7.39 and 4.27), 3 formulas each. It stands for

```bash
-n 350 --steps 3 --per-ratio 3 --side unsat --timeout 3600 --max-proof-mb 5000 \
    --families up-fld-hbr
```

The solve timeout (1 hour) and the proof limit are raised for the hardest formula: near the
threshold a solver takes minutes and writes up to about 4 GB of proof, so the run needs about
6 GB free (see Disk space). Each proof check gets the default minute. drat-trim can't finish the
largest DRAT proofs within that: they delete nothing, so every lemma ever learned stays in its
clause database, and at n = 350 near the threshold a check takes over half an hour.

`random-k-sat.py --budget S` can replace `--per-ratio` with a time budget: S seconds of solving
for each (k, n, side) sweep, split over its ratios, each generating formulas until its share of
what's left is spent (a formula started within it is finished).

Options given with it override these, as they come after them: `--scale --per-ratio 3`,
`--scale --steps 5`, `--scale --budget 3600` (as many formulas as fit in an hour), `--scale -n 300`,
`--scale --families up-fld up-fld-hbr` (also without hyper binary resolution),
`--scale --check-timeout 600 --keep-proofs`.
The run is named `scale_<date>_<time>`.

## The logger interface

A logger is a folder containing **either** an executable named `solve` **or**
`dpll.py` (run with `python3`). It is called as

```
<entry point> FORMULA.cnf PROOF
```

and must print, in SAT competition format:

| Output | When |
|---|---|
| `s UNSATISFIABLE` | UNSAT; `PROOF` holds a DRAT or LRAT refutation ending in the empty clause |
| `s SATISFIABLE` and `v ... 0` lines | SAT; the model is checked against the formula |
| `c solve-time <seconds>` | optional; solving time excluding startup (otherwise wall time is used) |
| `c tree-nodes <n>`, `c failed-literals <n>` | optional |

Exit codes 10 (SAT) and 20 (UNSAT) are conventional but not required. A proof
written for a SAT formula is deleted. The proof's format is read from its first line
that isn't a comment (an LRAT line starts with a clause ID, and has two 0s or a `d`
second); with `--keep-proofs` it's kept as `proofs/<logger>/<formula>.drat` or `.lrat`.

Labels are the folder name without the `dpll-logger-` prefix. Give your own
label with `--solver label=path`.

## Analysing a run again

```bash
python3 benchmark/visualize-benchmarks.py <run>                      # all loggers
python3 benchmark/visualize-benchmarks.py <run> --verify             # check kept proofs again
python3 benchmark/visualize-benchmarks.py <run> --solvers failed-paths-up-fld resolution-refutation-up-fld
```

The checks made while solving are in `results.csv`, and every analysis reports them. A run
made with `--keep-proofs` can be checked again, e.g. with more time:

```bash
python3 benchmark/visualize-benchmarks.py <run> --verify --check-timeout 7200 --jobs 1
```

`--solvers` analyses a subset and writes to `<run>/subsets/<a>+<b>/`, so the
full analysis is never overwritten.

Check results are `VERIFIED`, `TIMEOUT` (ran out of checking time,
`--check-timeout`) or `FAILED`. Only `FAILED` makes `run-benchmarks.sh` exit
non-zero.

With `--keep-trimmed` (to `random-k-sat.py`, or to `visualize-benchmarks.py --verify`), each
verified proof is also kept as its checker trimmed it, in
`<run>/trimmed-proofs/<logger>/<formula>.drat` (drat-trim's `-l` output: only the
lemmas it needed, so `core lemmas` is its length) or `<formula>.lrat` (lrat-trim's
output proof, in ASCII: the added clauses it needed, with deletions it adds). The
trimmed proof is written in the same, timed call that checks it. Neither checker
copies the loggers' comments into it.

Every logger at a ratio is compared on the same formulas, so one that times out
on the hardest formulas can't look better for it. Solve and wall time: the
median over every formula, a run that didn't finish (timeout, proof size limit,
error) counted as infinitely slow, so the median is exact; a point is left out
when half or more didn't finish. Every other metric: the median over the
formulas every logger at that ratio finished (proved UNSAT, verified), which
`summary.csv` counts in common_finished / common_unsat / common_verified. A point
where some logger didn't finish some formula is drawn hollow. The console totals
use the formulas every logger finished over the whole run. Counts (lemmas,
nodes, ...) use a scale that is linear below 1 and log above, so 0 is drawn.
