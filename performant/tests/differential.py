#!/usr/bin/env python3
"""
Checks that every C solver is faithful to its Python prototype, by running both on the
same formulas. The prototypes are imported and run unmodified.

    python3 tests/differential.py [--checked] [--seed N] [--count N]

For every solver, what must match the prototype exactly:

    the proof        byte for byte
    stdout           every line but `c solve-time`: the verdict, the model, the skipped
                     resolution rate (the C solvers' extra statistics, printed with
                     DPLL_STATS=1, are left out)
    the exit code
    the tree         the number of search() calls

Only the up-fld-hbr solvers are tested for now (see SOLVERS; uncomment a line to add one back).

Also, for the C solvers: every UNSAT proof verifies, a failed paths proof (DRAT) with drat-trim
and a resolution refutation proof (LRAT) with lrat-trim (both built by 'make' at the repo root,
or set DRAT_TRIM / LRAT_TRIM); the reported counts match the proof file; and the tree has the
expected shape (see check_invariants).

Some random formulas have repeated literals and tautologies, which the prototypes treat in
their own way (`1 1` isn't unit), so the C solvers must too.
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


def fld_runner(skeleton, make_logger, search=None):
    """Like up_runner, but lookahead() also calls propagate, once per probe: only the calls
    made by search() count as nodes. `search` replaces skeleton.dpll if the logger has its own
    (up-fld's resolution refutation, which numbers the formula's clauses for LRAT first)."""
    search = search or skeleton.dpll
    def run(clauses):
        nodes = [0]
        original = skeleton.propagate
        def counted(*args):
            if sys._getframe(1).f_code.co_name == "search":
                nodes[0] += 1
            return original(*args)
        skeleton.propagate = counted
        try:
            logger = make_logger()
            model, ref = search(clauses, logger)
        finally:
            skeleton.propagate = original
        return model, ref, logger, nodes[0]
    return run


# label, family, folder, largest n in the random formulas
SOLVERS = [
    # ("failed-paths-no-up", "no-up", "dpll-logger-failed-paths-no-up", 18),
    # ("resolution-refutation-no-up", "no-up", "dpll-logger-resolution-refutation-no-up", 18),
    # ("failed-paths-up", "up", "dpll-logger-failed-paths-up", 40),
    # ("resolution-refutation-up", "up", "dpll-logger-resolution-refutation-up", 40),
    # ("failed-paths-up-fld", "up-fld", "dpll-logger-failed-paths-up-fld", 100),
    # ("resolution-refutation-up-fld", "up-fld", "dpll-logger-resolution-refutation-up-fld", 100),
    ("failed-paths-up-fld-hbr", "up-fld-hbr", "dpll-logger-failed-paths-up-fld-hbr", 100),
    ("resolution-refutation-up-fld-hbr", "up-fld-hbr", "dpll-logger-resolution-refutation-up-fld-hbr", 100),
]


def build_prototypes():
    runners = {}
    for family in dict.fromkeys(fam for _, fam, _, _ in SOLVERS):   # the families tested, in order
        skeleton, loggers = load_family(family)
        for label, fam, folder, _ in SOLVERS:
            if fam != family:
                continue
            module = loggers[folder]
            if family == "no-up":
                make = getattr(module, "FailedPaths", None) or module.ResolutionRefutation
                runners[label] = no_up_runner(skeleton, make)
            else:
                make = getattr(module, "FailedPaths", None) or module.ResolutionRefutation
                if family == "up":
                    runners[label] = up_runner(skeleton, make)
                else:
                    runners[label] = fld_runner(skeleton, make, getattr(module, "dpll", None))
    return runners


def random_formula(rng, n, k, ratio, messy=False):
    """Random k-SAT. If `messy`, some clauses also repeat a literal, or contain a literal
    and its negation, at random positions."""
    m = max(1, round(n * ratio))
    clauses = []
    for _ in range(m):
        clause = [v if rng.random() < 0.5 else -v for v in rng.sample(range(1, n + 1), k)]
        if messy and rng.random() < 0.3:
            lit = rng.choice(clause)
            clause.insert(rng.randint(0, len(clause)), lit if rng.random() < 0.8 else -lit)
        clauses.append(clause)
    return clauses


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
        "unit-repeated-sat": ("p cnf 2 2\n1 1 0\n-1 2 2 0\n", [[1, 1], [-1, 2, 2]]),
        "unit-repeated-unsat": ("p cnf 1 2\n1 1 0\n-1 -1 0\n", [[1, 1], [-1, -1]]),
        "mixed-repeats-unsat": ("p cnf 2 4\n1 2 1 0\n-1 2 2 0\n1 -2 -2 0\n-1 -2 -1 0\n",
                                [[1, 2, 1], [-1, 2, 2], [1, -2, -2], [-1, -2, -1]]),
    }


SOLVER_ENV = {**os.environ, "DPLL_STATS": "1"}   # the environment for the C solvers
STATS = ("tree-nodes", "tree-inner-nodes", "tree-leaves", "logged-lemmas", "proof-literals",
         "failed-literals", "probes", "propagations", "hbr-clauses",
         "hbr-used")


def prototype_stdout(model, logger):
    """What dpll_cli.main prints, without the solve time."""
    lines = ["s UNSATISFIABLE" if model is None else "s SATISFIABLE"]
    if model is not None:
        lines.append("v " + " ".join(str(l) for l in sorted(model, key=abs)) + " 0")
    lines.append(f"c skipped-resolution-rate {logger.skipped_resolution_rate():.6f}")
    return lines


def comparable_stdout(stdout):
    """The C solver's stdout without the solve time and the extra statistics."""
    return [l for l in stdout.splitlines()
            if not l.startswith("c solve-time ") and not any(l.startswith(f"c {k} ") for k in STATS)]


def run_c(binary, cnf, proof):
    proc = subprocess.run([str(binary), str(cnf), str(proof)], capture_output=True, text=True,
                          timeout=300, env=SOLVER_ENV)
    stats = {m.group(1): m.group(2) for m in re.finditer(r"^c (\S+) (\S+)$", proc.stdout, re.M)}
    verdict = next((l for l in proc.stdout.splitlines() if l.startswith("s ")), None)
    values = next((l for l in proc.stdout.splitlines() if l.startswith("v ")), None)
    return proc, verdict, values, stats


def lemma_lines(proof_text):
    """The proof's lemmas: its lines but the blank ones and the comments."""
    return [l for l in proof_text.splitlines() if l.strip() and not l.startswith("c")]


def lemma_kinds(proof_text):
    """Failed paths: the lemmas by the kind their comment names."""
    kinds = Counter()
    lines = proof_text.splitlines()
    for comment, lemma in zip(lines, lines[1:]):
        if not comment.startswith("c") or lemma.startswith("c"):
            continue
        if comment.startswith("c conflict "):
            kinds["conflict"] += 1
        elif comment.startswith("c both branches "):
            kinds["branch"] += 1
        elif comment.startswith("c failed literal "):
            kinds["failed literal"] += 1
        elif comment.startswith("c hyper binary resolvent "):
            kinds["hyper binary"] += 1
        else:
            kinds["unknown"] += 1
    return kinds


def is_lrat(proof_text):
    """Whether a proof is LRAT: an LRAT line has a clause ID first, and an addition line two 0s
    (after the literals, after the hints), where a DRAT line has one 0, at the end."""
    lines = lemma_lines(proof_text)
    if not lines:
        return False
    tokens = lines[0].split()
    return (len(tokens) > 1 and tokens[1] == "d") or tokens.count("0") >= 2


def lemma_literals(line, lrat):
    """The literals of a lemma: in LRAT, those between the ID and the first 0."""
    tokens = line.split()
    return tokens[1:tokens.index("0", 1)] if lrat else tokens[:-1]


def check_invariants(label, verdict, stats, proof_text):
    """The shape of the tree, and the counts against the proof file. Returns problems."""
    problems = []
    nodes = int(stats["tree-nodes"])
    inner = int(stats["tree-inner-nodes"])
    leaves = int(stats["tree-leaves"])
    failed = int(stats["failed-literals"])
    lemmas = int(stats["logged-lemmas"])
    lines = lemma_lines(proof_text)
    if lemmas != len(lines):
        problems.append(f"logged-lemmas {lemmas} but the proof has {len(lines)} lines")
    lrat = is_lrat(proof_text)
    literals = sum(len(lemma_literals(l, lrat)) for l in lines)
    if int(stats["proof-literals"]) != literals:
        problems.append(f"proof-literals {stats['proof-literals']} but the proof has {literals}")
    if verdict == "s UNSATISFIABLE":
        if nodes != 2 * inner + 1 or leaves != inner + 1:   # a full binary tree
            problems.append(f"not a full binary tree: {nodes} nodes, {inner} inner, {leaves} leaves")
        # failed paths: one lemma per first child, plus the root, plus the failed literals and
        # hyper binary resolvents the proof needs (at most all of them), counted by their comments
        if label.startswith("failed-paths"):
            kinds = lemma_kinds(proof_text)
            nodes_logged = kinds["conflict"] + kinds["branch"]
            if nodes_logged != inner + 1:
                problems.append(f"{nodes_logged} node lemmas, expected {inner} inner + 1")
            if kinds["failed literal"] > failed:
                problems.append(f"{kinds['failed literal']} failed literal lemmas, but only {failed} found")
            if kinds["hyper binary"] > int(stats["hbr-clauses"]):
                problems.append(f"{kinds['hyper binary']} hyper binary lemmas, but only {stats['hbr-clauses']} learned")
            if sum(kinds.values()) != lemmas:
                problems.append(f"{sum(kinds.values())} lemmas by comment, but logged-lemmas {lemmas}")
    return problems


def find_drat_trim():
    if os.environ.get("DRAT_TRIM"):
        return os.environ["DRAT_TRIM"]
    return str(REPO / "bin" / "drat-trim")


def find_lrat_trim():
    if os.environ.get("LRAT_TRIM"):
        return os.environ["LRAT_TRIM"]
    return str(REPO / "bin" / "lrat-trim")


def lrat_trim(binary, cnf, proof):
    """lrat-trim exits with 20 once it has checked a proof of the empty clause (or the input has
    the empty clause)."""
    proc = subprocess.run([binary, str(cnf), str(proof)], capture_output=True, timeout=130)
    out = proc.stdout.decode(errors="replace")
    return proc.returncode == 20 and "s VERIFIED" in out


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
        SOLVER_ENV.update({"DYLD_INSERT_LIBRARIES": "/usr/lib/libgmalloc.dylib",
                           "MALLOC_FILL_SPACE": "1"})
        if args.strict_size:
            SOLVER_ENV["MALLOC_STRICT_SIZE"] = "1"
    checker = find_drat_trim()
    if not Path(checker).exists():
        sys.exit(f"drat-trim not found at {checker}: run 'make' at the repo root or set DRAT_TRIM")
    lrat_checker = find_lrat_trim()
    if not Path(lrat_checker).exists():
        sys.exit(f"lrat-trim not found at {lrat_checker}: run 'make' at the repo root or set LRAT_TRIM")
    OUT.mkdir(exist_ok=True)
    runners = build_prototypes()
    edges = edge_cases()
    failures = []
    table = []

    for label, family, folder, max_n in SOLVERS:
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
            messy = i % 4 == 3
            clauses = random_formula(rng, n, k, ratio, messy)
            text = f"p cnf {n} {len(clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)
            cases.append((f"random:{i}:n{n}:k{k}{':messy' if messy else ''}", text, clauses))

        tally = Counter()
        for name, text, clauses in cases:
            safe = re.sub(r"[^\w.-]", "_", f"{label}_{name}")
            # resolution refutation writes LRAT, failed paths DRAT
            ext = "lrat" if label.startswith("resolution-refutation") else "drat"
            cnf, proof = OUT / f"{safe}.cnf", OUT / f"{safe}.{ext}"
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
            want, got = prototype_stdout(model, logger), comparable_stdout(proc.stdout)
            if got != want:
                fail(f"stdout: python {want!r}, C {got!r}")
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
            if not same:
                fail(f"proof differs from the prototype's ({len(py_proof)} vs {len(c_proof)} bytes)")
            tally["py_lemmas"] += len(lemma_lines(py_proof))
            tally["c_lemmas"] += int(stats["logged-lemmas"])

            if model is None:
                tally["unsat"] += 1
                # The solver's input may have no header, on purpose; drat-trim and lrat-trim need
                # one. The clauses keep their order, so their LRAT IDs.
                nvars = max((abs(l) for c in clauses for l in c), default=0)
                checked = OUT / f"{safe}.checked.cnf"
                checked.write_text(f"p cnf {nvars} {len(clauses)}\n"
                                   + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))
                lrat = is_lrat(c_proof)
                ok = (lrat_trim(lrat_checker, checked, proof) if lrat
                      else drat_trim(checker, checked, proof))
                checked.unlink()
                if ok:
                    tally["verified"] += 1
                else:
                    fail(f"{'lrat-trim' if lrat else 'drat-trim'} rejected the proof")
            cnf.unlink()
            proof.unlink()

        table.append((label, tally))
        print(f"{label:<36} {tally['formulas']:>4} formulas ({tally['unsat']} UNSAT, {tally['sat']} SAT)  "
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
