#!/usr/bin/env python3
"""
Checks that every C solver is faithful to its Python prototype, by running both on the
same formulas. The prototypes are imported and run unmodified, except up-fld (see below).

    python3 tests/differential.py [--checked] [--seed N] [--count N]

What must match, and why:

    every solver     SAT/UNSAT, the model, and the size of the search tree. Unit propagation
                     has one fixed point, so watched literals can't change which nodes exist.
    failed paths     the proof, byte for byte: it only depends on the tree.
    no-up res. ref.  the proof, byte for byte: conflict clauses are chosen identically.
    up res. ref.     nothing beyond the tree. Watched literals can pick a different reason or
                     conflict clause, so the clauses can differ. The proof must still verify.

Also, for the C solvers: every UNSAT proof verifies with drat-trim, the reported counts match
the proof file, and the tree has the expected shape (see check_invariants).

The up-fld prototype's search() doesn't call lookahead() yet, and its resolution refutation
logger has no failed_literal. So up-fld is compared with search_with_lookahead below, which
wires the prototype's own propagate, lookahead and moms together, and for resolution refutation
with the logger methods the C version implements.
"""

import argparse
import glob
import importlib.util
import io
import os
import random
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

sys.dont_write_bytecode = True
sys.setrecursionlimit(100000)

HERE = Path(__file__).resolve().parent
PERFORMANT = HERE.parent
REPO = PERFORMANT.parent
PROTOTYPES = REPO / "prototypes" / "no-lookahead"
NL = PERFORMANT / "no-lookahead"
OUT = HERE / ".test-output"

sys.path.insert(0, str(PROTOTYPES))
from dpll_cli import parse_dimacs


def load_family(family):
    """Import a family's skeleton and loggers. They all use the same module names."""
    root = PROTOTYPES / family
    for name in ("dpll_skeleton", "proof_logger"):
        sys.modules.pop(name, None)
    sys.path.insert(0, str(root))
    spec = importlib.util.spec_from_file_location("dpll_skeleton", root / "dpll_skeleton.py")
    skeleton = importlib.util.module_from_spec(spec)
    sys.modules["dpll_skeleton"] = skeleton
    spec.loader.exec_module(skeleton)
    loggers = {}
    for folder in sorted(root.glob("dpll-logger-*")):
        spec = importlib.util.spec_from_file_location(f"{family}_{folder.name}".replace("-", "_"),
                                                      folder / "dpll.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        loggers[folder.name] = module
    sys.path.pop(0)
    return skeleton, loggers


def no_up_runner(skeleton, make_logger):
    def run(clauses):
        nodes = [0]
        original = skeleton.falsified
        def counted(*args):   # called once per search() node
            nodes[0] += 1
            return original(*args)
        skeleton.falsified = counted
        try:
            logger = make_logger()
            model, ref = skeleton.dpll(clauses, logger)
        finally:
            skeleton.falsified = original
        return model, ref, logger, nodes[0]
    return run


def up_runner(skeleton, make_logger):
    def run(clauses):
        nodes = [0]
        original = skeleton.propagate
        def counted(*args):   # called once per search() node
            nodes[0] += 1
            return original(*args)
        skeleton.propagate = counted
        try:
            logger = make_logger()
            model, ref = skeleton.dpll(clauses, logger)
        finally:
            skeleton.propagate = original
        return model, ref, logger, nodes[0]
    return run


def search_with_lookahead(skeleton, clauses, logger):
    """search() in up-fld/dpll_skeleton.py, with lookahead wired in."""
    variables = sorted({abs(lit) for c in clauses for lit in c})
    nodes = [0]

    def search(path, trail, reason):
        nodes[0] += 1
        conflict, trail, reason = skeleton.propagate(clauses, trail, reason)
        x = None
        if conflict is None:
            conflict, trail, reason, x = skeleton.lookahead(path, variables, trail, reason, clauses, logger)
        if conflict is not None:
            return None, logger.conflict_base_case(path, conflict, trail, reason)
        if x is None:
            return set(reason), None
        refs = []
        for lit in (x, -x):
            model, ref = search(path + [lit], trail + [lit], {**reason, lit: None})
            if model is not None:
                return model, None
            refs.append(ref)
        return None, logger.conflict_inductive_case(path, x, *refs)

    model, ref = search([], [], {})
    return model, ref, nodes[0]


def fld_runner(skeleton, make_logger):
    def run(clauses):
        logger = make_logger()
        model, ref, nodes = search_with_lookahead(skeleton, clauses, logger)
        return model, ref, logger, nodes
    return run


def fld_resolution_logger(module):
    """The prototype's logger, with the failed_literal design the C version implements."""
    class Logger(module.ResolutionRefutation):
        def __init__(self):
            super().__init__()
            self.failed = {}

        def analyze(self, conflict, trail, reason):
            clause, deps = set(conflict), []
            for lit in reversed(trail):
                r = reason[lit]
                if r is not None and -lit in clause:
                    key = tuple(sorted(set(r)))
                    if key in self.failed:
                        deps.append(self.failed[key])
                    clause = (clause - {-lit}) | (set(r) - {lit})
            node = module.ProofNode(clause=clause, parent1="derived", parent2="derived")
            node.deps = deps
            return node

        def conflict_base_case(self, path, clause, trail, reason):
            if not path and not trail:
                return module.ProofNode(clause=clause)
            return self.analyze(clause, trail, reason)

        def failed_literal(self, path, lit, conflict, trail, reason):
            node = self.analyze(conflict, trail, reason)
            self.failed[node.clause] = node
            return list(node.clause)

        def export_proof(self, root, proof):
            if root is None:
                return
            if root.parent1 is None and root.parent2 is None:
                proof.write("0\n")
                return
            seen, out = set(), []
            def dfs(n):
                if n is None or isinstance(n, str) or id(n) in seen:
                    return
                seen.add(id(n))
                for d in getattr(n, "deps", []):
                    dfs(d)
                dfs(n.parent1)
                dfs(n.parent2)
                out.append(n)
            dfs(root)
            for n in out:
                if n.parent1 is None and n.parent2 is None:
                    continue
                proof.write(" ".join(map(str, n.clause)) + " 0\n")

    return Logger


# label, family, folder, exact proof match?, largest n in the random formulas
SOLVERS = [
    ("failed-paths-no-up", "no-up", "dpll-logger-failed-paths-no-up", True, 18),
    ("resolution-refutation-no-up", "no-up", "dpll-logger-resolution-refutation-no-up", True, 18),
    ("failed-paths-up", "up", "dpll-logger-failed-paths-up", True, 40),
    ("resolution-refutation-up", "up", "dpll-logger-resolution-refutation-up", False, 40),
    ("failed-paths-up-fld", "up-fld", "dpll-logger-failed-paths-up-fld", True, 40),
    ("resolution-refutation-up-fld", "up-fld", "dpll-logger-resolution-refutation-up-fld", False, 40),
]


def build_prototypes():
    runners = {}
    for family in ("no-up", "up", "up-fld"):
        skeleton, loggers = load_family(family)
        for label, fam, folder, _, _ in SOLVERS:
            if fam != family:
                continue
            module = loggers[folder]
            if family == "no-up":
                make = getattr(module, "FailedPaths", None) or module.ResolutionRefutation
                runners[label] = no_up_runner(skeleton, make)
            elif family == "up":
                make = getattr(module, "FailedPaths", None) or module.ResolutionRefutation
                runners[label] = up_runner(skeleton, make)
            else:
                make = getattr(module, "FailedPaths", None) or fld_resolution_logger(module)
                runners[label] = fld_runner(skeleton, make)
    return runners


def random_formula(rng, n, k, ratio):
    m = max(1, round(n * ratio))
    return [[v if rng.random() < 0.5 else -v for v in rng.sample(range(1, n + 1), k)]
            for _ in range(m)]


def edge_cases():
    """Formulas that exercise the corners of the parser and the search."""
    php_3_2 = [[1, 2], [3, 4], [5, 6], [-1, -3], [-1, -5], [-3, -5], [-2, -4], [-2, -6], [-4, -6]]
    return {
        "no-clauses": ("p cnf 0 0\n", []),
        "empty-clause": ("p cnf 1 2\n1 0\n0\n", [[1], []]),
        "only-empty-clause": ("0\n", [[]]),
        "unit-sat": ("1 0\n", [[1]]),
        "unit-contradiction": ("1 0\n-1 0\n", [[1], [-1]]),
        "unit-chain": ("1 0\n-1 2 0\n-2 3 0\n-3 0\n", [[1], [-1, 2], [-2, 3], [-3]]),
        "sparse-variables": ("7 900 0\n-7 900 0\n7 -900 0\n-7 -900 0\n",
                             [[7, 900], [-7, 900], [7, -900], [-7, -900]]),
        "tautology": ("1 -1 2 0\n-2 0\n", [[1, -1, 2], [-2]]),
        "no-final-zero": ("1 2 0\n-1 -2", [[1, 2], [-1, -2]]),
        "comments-and-percent": ("c hi\np cnf 2 2\n  c indented\n1 2 0\n\n-1 0\n%\n0\n",
                                 [[1, 2], [-1], []]),
        "clause-across-lines": ("1\n2 0\n-1\n-2 0\n", [[1, 2], [-1, -2]]),
        "php-3-2": ("".join(" ".join(map(str, c)) + " 0\n" for c in php_3_2), php_3_2),
        "failed-literal-at-root": ("-1 2 0\n-1 -2 0\n1 3 0\n1 -3 0\n", [[-1, 2], [-1, -2], [1, 3], [1, -3]]),
    }


REPEATED_LITERALS = [
    ("unit-repeated-sat", "p cnf 2 2\n1 1 0\n-1 2 2 0\n", [[1, 1], [-1, 2, 2]]),
    ("unit-repeated-unsat", "p cnf 1 2\n1 1 0\n-1 -1 0\n", [[1, 1], [-1, -1]]),
    ("mixed-repeats-unsat", "p cnf 2 4\n1 2 1 0\n-1 2 2 0\n1 -2 -2 0\n-1 -2 -1 0\n",
     [[1, 2, 1], [-1, 2, 2], [1, -2, -2], [-1, -2, -1]]),
]


SOLVER_ENV = None   # the environment for the C solvers


def run_c(binary, cnf, proof):
    proc = subprocess.run([str(binary), str(cnf), str(proof)], capture_output=True, text=True,
                          timeout=300, env=SOLVER_ENV)
    stats = {m.group(1): m.group(2) for m in re.finditer(r"^c (\S+) (\S+)$", proc.stdout, re.M)}
    verdict = next((l for l in proc.stdout.splitlines() if l.startswith("s ")), None)
    values = next((l for l in proc.stdout.splitlines() if l.startswith("v ")), None)
    return proc, verdict, values, stats


def check_invariants(label, verdict, stats, proof_text):
    """The shape of the tree, and the counts against the proof file. Returns problems."""
    problems = []
    nodes = int(stats["tree-nodes"])
    inner = int(stats["tree-inner-nodes"])
    leaves = int(stats["tree-leaves"])
    failed = int(stats["failed-literals"])
    lemmas = int(stats["logged-lemmas"])
    lines = [l for l in proof_text.splitlines() if l.strip()]
    if lemmas != len(lines):
        problems.append(f"logged-lemmas {lemmas} but the proof has {len(lines)} lines")
    literals = sum(len(l.split()) - 1 for l in lines)
    if int(stats["proof-literals"]) != literals:
        problems.append(f"proof-literals {stats['proof-literals']} but the proof has {literals}")
    if verdict == "s UNSATISFIABLE":
        if nodes != 2 * inner + 1 or leaves != inner + 1:   # a full binary tree
            problems.append(f"not a full binary tree: {nodes} nodes, {inner} inner, {leaves} leaves")
        # failed paths: one lemma per first child, plus the root, plus each failed literal
        if label.startswith("failed-paths") and lemmas != inner + 1 + failed:
            problems.append(f"{lemmas} lemmas, expected {inner} inner + 1 + {failed} failed literals")
    return problems


def find_drat_trim():
    if os.environ.get("DRAT_TRIM"):
        return os.environ["DRAT_TRIM"]
    return str(REPO / "bin" / "drat-trim")


def drat_trim(binary, cnf, proof):
    proc = subprocess.run([binary, str(cnf), str(proof), "-t", "120"], capture_output=True, timeout=130)
    out = proc.stdout.decode(errors="replace").replace("\r", "")
    # drat-trim exits with 1 after "c trivial UNSAT", when the input has an empty clause.
    return "s VERIFIED" in out and (proc.returncode == 0 or "c trivial UNSAT" in out)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--checked", action="store_true",
                   help="test the solve-checked builds, under guard-page malloc on macOS")
    p.add_argument("--strict-size", action="store_true",
                   help="with --checked: end each allocation exactly at a guard page")
    p.add_argument("--seed", type=int, default=2026)
    p.add_argument("--count", type=int, default=120, help="random formulas per solver")
    args = p.parse_args()

    binary_name = "solve-checked" if args.checked else "solve"
    global SOLVER_ENV
    if args.checked and sys.platform == "darwin":
        SOLVER_ENV = {**os.environ, "DYLD_INSERT_LIBRARIES": "/usr/lib/libgmalloc.dylib",
                      "MALLOC_FILL_SPACE": "1"}
        if args.strict_size:
            SOLVER_ENV["MALLOC_STRICT_SIZE"] = "1"
    checker = find_drat_trim()
    if not Path(checker).exists():
        sys.exit(f"drat-trim not found at {checker}: run 'make' at the repo root or set DRAT_TRIM")
    OUT.mkdir(exist_ok=True)
    runners = build_prototypes()
    edges = edge_cases()
    failures = []
    table = []

    for label, family, folder, exact, max_n in SOLVERS:
        binary = NL / family / folder / binary_name
        if not binary.exists():
            sys.exit(f"{binary} not found: run 'make{' checked' if args.checked else ''}'")
        rng = random.Random(f"{args.seed}/{label}")
        cases = [(f"edge:{name}", text, clauses) for name, (text, clauses) in edges.items()]
        for f in sorted(glob.glob(str(PROTOTYPES / "up" / "dpll-logger-failed-paths-up" / "tests" / "*" / "*.cnf"))):
            cases.append((f"test:{Path(f).stem}", Path(f).read_text(), parse_dimacs(f)))
        for i in range(args.count):
            n = rng.randint(4, max_n)
            k = rng.choice([2, 3, 3, 3, 3, 4]) if n >= 4 else 3
            ratio = {2: rng.uniform(0.5, 2.5), 3: rng.uniform(2.5, 8.0), 4: rng.uniform(6.0, 16.0)}[k]
            clauses = random_formula(rng, n, k, ratio)
            text = f"p cnf {n} {len(clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)
            cases.append((f"random:{i}:n{n}:k{k}", text, clauses))

        tally = Counter()
        for name, text, clauses in cases:
            safe = re.sub(r"[^\w.-]", "_", f"{label}_{name}")
            cnf, proof = OUT / f"{safe}.cnf", OUT / f"{safe}.drat"
            cnf.write_text(text)

            def fail(why):
                failures.append(f"{label} {name}: {why}")
                tally["failed"] += 1

            model, ref, logger, py_nodes = runners[label](clauses)
            buffer = io.StringIO()
            logger.export_proof(ref, buffer)
            py_proof = buffer.getvalue()

            proc, verdict, values, stats = run_c(binary, cnf, proof)
            tally["formulas"] += 1
            if proc.returncode not in (10, 20) or verdict is None:
                fail(f"exit {proc.returncode}: {proc.stderr.strip()[-300:]}")
                continue
            c_proof = proof.read_text()

            py_verdict = "s UNSATISFIABLE" if model is None else "s SATISFIABLE"
            if verdict != py_verdict:
                fail(f"verdict: python {py_verdict}, C {verdict}")
                continue
            if (proc.returncode == 20) != (model is None):
                fail(f"exit code {proc.returncode} with {verdict}")
            if model is not None:
                py_values = "v " + " ".join(str(l) for l in sorted(model, key=abs)) + " 0"
                if values != py_values:
                    fail(f"model: python {py_values!r}, C {values!r}")
                true = {int(t) for t in values.split()[1:]}
                if not all(any(l in true for l in c) for c in clauses):
                    fail("the model doesn't satisfy the formula")
                tally["sat"] += 1
            if int(stats["tree-nodes"]) != py_nodes:
                fail(f"tree size: python {py_nodes}, C {stats['tree-nodes']}")
            for problem in check_invariants(label, verdict, stats, c_proof):
                fail(problem)

            same = c_proof == py_proof
            tally["same_proof"] += same
            if exact and not same:
                fail(f"proof differs from the prototype's ({len(py_proof)} vs {len(c_proof)} bytes)")
            tally["py_lemmas"] += sum(1 for l in py_proof.splitlines() if l.strip())
            tally["c_lemmas"] += int(stats["logged-lemmas"])

            if model is None:
                tally["unsat"] += 1
                # The solver's input may have no header, on purpose; drat-trim needs one.
                nvars = max((abs(l) for c in clauses for l in c), default=0)
                checked = OUT / f"{safe}.checked.cnf"
                checked.write_text(f"p cnf {nvars} {len(clauses)}\n"
                                   + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))
                ok = drat_trim(checker, checked, proof)
                checked.unlink()
                if ok:
                    tally["verified"] += 1
                else:
                    fail("drat-trim rejected the proof")
            cnf.unlink()
            proof.unlink()

        # Repeated literals in a clause: the prototypes count `1 1` as two unassigned literals,
        # so it's not unit there, while here it is. The trees can differ; the answers can't.
        for name, text, clauses in REPEATED_LITERALS:
            safe = re.sub(r"[^\w.-]", "_", f"{label}_repeat_{name}")
            cnf, proof = OUT / f"{safe}.cnf", OUT / f"{safe}.drat"
            cnf.write_text(text)
            model, _, _, _ = runners[label](clauses)
            proc, verdict, values, stats = run_c(binary, cnf, proof)
            want = "s UNSATISFIABLE" if model is None else "s SATISFIABLE"
            if verdict != want:
                failures.append(f"{label} repeat:{name}: python {want}, C {verdict}")
                tally["failed"] += 1
            elif model is None and not drat_trim(checker, cnf, proof):
                failures.append(f"{label} repeat:{name}: drat-trim rejected the proof")
                tally["failed"] += 1
            cnf.unlink()
            proof.unlink()

        table.append((label, tally))
        print(f"{label:<30} {tally['formulas']:>4} formulas ({tally['unsat']} UNSAT, {tally['sat']} SAT)  "
              f"verified {tally['verified']}/{tally['unsat']}  "
              f"identical proofs {tally['same_proof']}/{tally['formulas']}  "
              f"lemmas python {tally['py_lemmas']} / C {tally['c_lemmas']}  "
              f"failures {tally['failed']}", flush=True)

    if failures:
        print(f"\n{len(failures)} FAILURES")
        for f in failures[:40]:
            print(" ", f)
        sys.exit(1)
    print("\nall checks passed")


if __name__ == "__main__":
    main()
