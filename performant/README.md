# Performant solvers

C implementations of the solvers in `prototypes/no-lookahead/`, with the same structure and the same
techniques, and built for speed: watched literals, no copying down the recursion, buffered proof output.

```bash
cd performant
make                 # one `solve` executable in each logger folder
make test            # compare every solver with its Python prototype
no-lookahead/up/dpll-logger-failed-paths-up/solve FORMULA.cnf PROOF.drat
```

Benchmarks are described in [benchmark/README.md](../benchmark/README.md). They run these solvers by default
(`benchmark/run-benchmarks.sh` builds them first) and read the `DPLL_STATS=1` counts below.

## Layout

It mirrors the prototypes. Each family has its skeleton and logger interface, and each logger only implements
that interface.

| Prototype | Here |
|---|---|
| `no-lookahead/dpll_cli.py` | `no-lookahead/dpll_cli.{h,c}`, `formula.{h,c}` (parsing), `proof_writer.{h,c}` (output) |
| `<family>/dpll_skeleton.py` | `<family>/dpll_skeleton.c` |
| `<family>/proof_logger.py` | `<family>/proof_logger.h`: a struct of function pointers, the counterpart of the `Protocol` |
| `<family>/<logger>/dpll.py` | `<family>/<logger>/dpll.c` |
| `ProofNode`, the export code | `no-lookahead/proof_tree.{h,c}`, shared by the four resolution loggers |
| `analyze` | `no-lookahead/analyze.{h,c}`, shared by the three with unit propagation |
| `propagate` | `no-lookahead/propagate.{h,c}`, shared by `up` and `up-fld` |

The prototypes repeat those last three in each family. Here they're shared, so a fix can't miss a copy.

## Faithful to what

Every solver behaves exactly as its prototype. `tests/differential.py` runs the Python prototypes alongside the C
solvers on random and edge-case formulas, including formulas with repeated literals and tautologies, and requires, for
every solver:

| Must match the prototype exactly |
|---|
| the proof, byte for byte |
| stdout, except `c solve-time`: the verdict, the model, the skipped resolution rate |
| the exit code and the size of the search tree |

It also checks every UNSAT proof with `drat-trim` (`lrat-trim` for an LRAT proof), the reported counts against the
proof file, and the shape of the tree.

### LRAT

The resolution refutation loggers of `up-fld` and `up-fld-hbr` write their proofs in LRAT, not DRAT: each lemma has an ID, counting up from
the formula's last clause, and as hints the clauses it was resolved from (`pt_export_lrat` in `proof_tree.c`, and
`analyze_lrat`, which keeps an analysis result's reasons in trail order, then the conflict clause). A failed literal's
refutation is still not written: its hints stand in for it in the close's hints. Check a proof with
`bin/lrat-trim FORMULA.cnf PROOF.lrat`. The other resolution loggers (`up`, `no-up`) still write DRAT.

In `up-fld-hbr`, the used hyper binary resolution lemmas are written first, numbered in the order learned, each with
the hints of the analysis that derived it, kept when it was learned. An analysis may resolve with a lemma, and the
clause numbers of learned clauses are reused once the search leaves their node, so analyses name a lemma by its
lemma number (`lrat_clause_id` in `analyze.h`, with `HbrLemmas.lemma_of`), and the export maps those names to the
IDs it wrote (`LratIds`, `pt_export_lrat_ids`).

The extra statistics (`c tree-nodes`, `c logged-lemmas`, ...) are only printed with `DPLL_STATS=1` in the environment,
so by default the output has the prototype's lines and no others.

### What that takes

- **Unit propagation replays the prototype's scan.** The prototype's `propagate` visits the clauses in order, in passes,
  and which clause becomes a literal's reason, which conflict is found, and the order of the trail all follow from that
  order; `analyze` follows the reasons. `propagate.c` gets the same result without rescanning: two watched literals
  notice when a clause becomes unit or falsified, and the clause is queued for the visit the prototype would make next
  (later in the same pass, or in the next one). See `propagate.h`.
- **Repeated literals are kept.** In the prototypes `1 1` has two unassigned occurrences, so it isn't unit, and
  `moms` counts a clause once however often a literal repeats in it.
- **`up` propagates each node from its decisions**, as its prototype does, rather than extending the parent's
  assignment: the reasons can depend on where propagation starts.

Variables are renamed to their rank among those that occur, internally; the order is unchanged, and the output uses the
original names.

### Comments in the proofs

Every proof starts with a `c` line naming the logger, and every lemma follows a `c` line saying where in the search
tree it comes from and why it was logged (`proof_comments.{h,c}`, the counterpart of
`prototypes/no-lookahead/proof_comments.py`, with the same text). drat-trim skips comments. The failed paths loggers
show the node's whole path of decisions and, at a conflict, the clause falsified. The resolution loggers write at the end
from the proof tree, whose nodes keep only the depth and one literal, so their comments give those. Comments aren't
counted in `logged-lemmas` or `proof-literals`, and `differential.py` and the benchmarks skip them when they count, but
they do add to a proof's size on disk, including against the benchmark's proof size limit.

### Changes in how the work is done, not in the results

- `no-up` watches one literal in each clause, where the prototype rescans the clauses at every node. Every clause
  falsified at a node is on the watch list of the literal just falsified, so taking the lowest numbered one gives the
  clause the prototype's scan finds.
- `up-fld` keeps one trail and undoes it, where the prototype copies `trail` and `reason` down the recursion and into
  each probe.
- `moms` scans the clauses once per pass of `lookahead` instead of once per variable, and skips weights in a pass that
  will be repeated. The assignment doesn't change within a pass that keeps its weights, so the weights are the same.
- Failed paths streams lemmas as they're derived, in the same order the prototype stores them, until the first failed
  literal (or hyper binary lemma). From then on it keeps them, as whether one is needed is known only at the end.
- When an inductive step reuses one child, the other child's subtree is recycled at once, so memory follows the live
  proof.

## Testing

| Command | Checks |
|---|---|
| `python3 tests/differential.py` | everything above (`--count N` random formulas per solver, `--seed N`) |
| `make checked && python3 tests/differential.py --checked` | the same under UBSan, with macOS guard-page malloc catching overruns and use after free, and the node pool off |
| `... --checked --strict-size` | also ends each allocation exactly at a guard page, so small overruns can't hide in padding |

AddressSanitizer hangs at startup on this machine's toolchain, even on hello world, which is why guard-page malloc is used. Where
ASan works: `make checked SANITIZE=address,undefined`.

Requires `bin/drat-trim` and `bin/lrat-trim` (run `make` at the repo root), or `DRAT_TRIM=...` and `LRAT_TRIM=...`.
