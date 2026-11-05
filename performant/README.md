# Performant solvers

C implementations of the solvers in `prototypes/no-lookahead/`, with the same structure and the same
techniques, and built for speed: watched literals, no copying down the recursion, buffered proof output.

```bash
cd performant
make                 # one `solve` executable in each logger folder
make test            # compare every solver with its Python prototype
no-lookahead/up/dpll-logger-failed-paths-up/solve FORMULA.cnf PROOF.drat
```

Benchmarks are described in [benchmark/README.md](benchmark/README.md).

## Layout

It mirrors the prototypes. Each family has its skeleton and logger interface, and each logger only implements
that interface.

| Prototype | Here |
|---|---|
| `no-lookahead/dpll_cli.py` | `no-lookahead/dpll_cli.{h,c}`, `formula.{h,c}` (parsing), `proof_writer.{h,c}` (output) |
| `<family>/dpll_skeleton.py` | `<family>/dpll_skeleton.c` |
| `<family>/proof_logger.py` | `<family>/proof_logger.h`: a struct of function pointers, the counterpart of the `Protocol` |
| `<family>/<logger>/dpll.py` | `<family>/<logger>/dpll.c` |
| `ProofNode`, the export code | `no-lookahead/proof_tree.{h,c}`, shared by the three resolution loggers |
| `analyze` | `no-lookahead/analyze.{h,c}`, shared by the two with unit propagation |
| `propagate` | `no-lookahead/propagate.{h,c}`, shared by `up` and `up-fld` |

The prototypes repeat those last three in each family. Here they're shared, so a fix can't miss a copy.

## Faithful to what

`tests/differential.py` runs the Python prototypes alongside the C solvers on random and edge-case formulas:

| | Must match the prototype |
|---|---|
| every solver | SAT/UNSAT, the model, the size of the search tree |
| failed paths (all three) | the proof, byte for byte |
| resolution refutation, no-up | the proof, byte for byte |
| resolution refutation, up and up-fld | nothing further; the proof must verify (see below) |

It also checks every UNSAT proof with `drat-trim`, the reported counts against the proof file, and the shape of the tree.

### Where the C version differs

1. **Resolution refutation with unit propagation can write different clauses.** Unit propagation has one fixed point,
   so watched literals assign the same literals and find conflicts in the same cases, and the tree is the same. But they can
   pick a different clause as a literal's reason, or as the conflict, and `analyze` starts from those. The proofs stay valid
   and come out about the same size. Matching the prototype's choice would mean its repeated scan, which is what this avoids.

2. **`up` extends the parent's assignment**, where the prototype propagates each node from its decisions. The tree is the
   same; this is one more source of the differences in point 1. (`up-fld` already carries the trail down in the prototype.)

3. **`up-fld` runs lookahead, which the prototype doesn't yet.** The prototype has `preselect`, `moms`, `lookahead` and failed paths'
   `failed_literal`, but its `search()` doesn't call `lookahead()`, and its resolution refutation logger has no
   `failed_literal`. Here `search()` calls it, as the prototype's functions intend, and resolution refutation implements the
   planned design: a failed literal's clause comes from `analyze`, becomes the reason for its negation, and is a dependency of
   any clause derived through it, so the proof is a DAG. The test wires the prototype's own functions together in the same way to
   compare against. When the prototype gets its own wiring, this should be revisited against it.

4. **Repeated literals in a clause are removed when parsing.** The prototypes count `1 1` as two unassigned literals, so it
   isn't unit there, and the tree can differ on such formulas. The answers can't, and the test checks that. The benchmark's random formulas
   have no repeats.

5. **Variables are renamed to their rank** among those that occur, internally. The output uses the original names.

### Other changes in how the work is done, not in the results

- `no-up` watches one literal in each clause, where the prototype rescans the clauses at every node. Every clause
  falsified at a node is on the watch list of the literal just falsified, so taking the lowest numbered one gives the clause the
  prototype's scan finds.
- `moms` scans the clauses once per pass of `lookahead` instead of once per variable, and skips weights in a pass that will be repeated.
  The assignment doesn't change within a pass that keeps its weights, so the weights are the same.
- Failed paths streams lemmas as they're derived, in the same order the prototype stores them.
- When an inductive step reuses one child, the other child's subtree is recycled at once, so memory follows the live proof.

## Testing

| Command | Checks |
|---|---|
| `python3 tests/differential.py` | everything above (`--count N` random formulas per solver, `--seed N`) |
| `make checked && python3 tests/differential.py --checked` | the same under UBSan, with macOS guard-page malloc catching overruns and use after free, and the node pool off |
| `... --checked --strict-size` | also ends each allocation exactly at a guard page, so small overruns can't hide in padding |

AddressSanitizer hangs at startup on this machine's toolchain, even on hello world, which is why guard-page malloc is used. Where
ASan works: `make checked SANITIZE=address,undefined`.

Requires `bin/drat-trim` (run `make` at the repo root) or `DRAT_TRIM=/path/to/drat-trim`.
