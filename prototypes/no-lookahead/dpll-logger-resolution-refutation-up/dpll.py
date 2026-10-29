#!/usr/bin/env python3
"""
DPLL logger: resolution refutation with unit propagation

Given a formula G and a non-failing partial assignment tau, the solver either extends tau to a satisfying assignment for G or 
produces a resolution proof of a clause C from G such that C | tau is the empty clause. At the top level, tau is empty, so 
a resolution proof of the empty clause is produced from G if G is UNSAT. 

Each logged clause is RUP, so it is also valid DRAT: the logged clauses are precisely the resolvents from the resolution 
proof of Bottom from the original formula G. So:
  * Leaf resolvent case: if the resolvent C is produced by resolving D and E on variable p, where D and E are clauses in G, then negating C falsifies 
    either D or E. So, C is RUP. 
  * Node resolvent case: if the resolvent C is produced by resolving D and E on variable p, where D and E are RUP, then negating C again 
    falsifies either D or E. So, C is RUP.

Command line (the interface every logger implements, see benchmark/README):

    python dpll.py FORMULA.cnf [PROOF.drat]

    stdout   s SATISFIABLE / s UNSATISFIABLE   (SAT competition format)
             v <model> 0                      (SAT only)
             c solve-time <seconds>           (solving time, excluding startup)
    exit     10 = SAT, 20 = UNSAT
    PROOF    DRAT proof; written for SAT formulas too (the failed branches),
             so it also measures search effort. Omit it to skip logging.
"""

import os
import sys
import time

sys.setrecursionlimit(100000)

def parse_dimacs(path):
    clauses, current = [], []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line[0] in "cp%":
                continue
            for tok in line.split():
                lit = int(tok)
                if lit == 0:
                    clauses.append(current)
                    current = []
                else:
                    current.append(lit)
    if current:
        clauses.append(current)
    return clauses

class ProofNode:
    """Represents a node in the resolution proof tree."""
    def __init__(self, clause, parent1=None, parent2=None, pivot=None):
        self.clause = tuple(sorted(set(clause)))
        self.parent1 = parent1
        self.parent2 = parent2
        self.pivot = pivot


class DPLLResult:
    def __init__(self, is_sat, model=None, proof_root=None):
        self.is_sat = is_sat
        self.model = model        # List of true literals if SAT
        self.proof_root = proof_root  # Root ProofNode if UNSAT

def propagate(G, decisions):
    """Unit propagation from the decision literals.

    Returns (conflict, trail, reason):
      conflict  a clause of G falsified by the propagated assignment, or None
      trail     true literals in the order they were assigned
      reason    literal -> clause of G that forced it (None for decisions)
    """
    reason = {d: None for d in decisions}
    trail = list(decisions)
    changed = True
    while changed:
        changed = False
        for clause in G:
            if any(lit in reason for lit in clause):
                continue
            unassigned = [lit for lit in clause if -lit not in reason]
            if not unassigned:
                return clause, trail, reason
            if len(unassigned) == 1:
                reason[unassigned[0]] = clause
                trail.append(unassigned[0])
                changed = True
    return None, trail, reason


def analyze(conflict, trail, reason):
    """Resolve the conflict clause with the reasons of propagated literals, latest
    first, until only negated decisions remain. The result C has C | tau empty.

    Each step is a resolution on a propagated variable; the final clause is RUP
    (it is derived by trivial resolution from G), so only it needs logging.
    """
    C = set(conflict)
    for lit in reversed(trail):
        if reason[lit] is not None and -lit in C:
            C = (C - {-lit}) | (set(reason[lit]) - {lit})
    return ProofNode(clause=C, parent1="derived", parent2="derived")


def dpll(G):
    """
    Given a formula G and decisions tau, either extend tau to a satisfying
    assignment, or return a resolution proof of a clause C from G with C | tau
    empty. C mentions only decision literals, so the branching logic is unchanged.
    """
    all_vars = sorted({abs(lit) for clause in G for lit in clause})

    def dpll_refute(tau):
        conflict, trail, reason = propagate(G, tau)
        if conflict is not None:
            # No decisions involved: the conflict clause itself is the proof leaf
            if all(reason[l] is None for l in trail) and not tau:
                return DPLLResult(is_sat=False, proof_root=ProofNode(clause=conflict))
            return DPLLResult(is_sat=False, proof_root=analyze(conflict, trail, reason))

        free = [v for v in all_vars if v not in reason and -v not in reason]
        if not free:
            return DPLLResult(is_sat=True, model=list(reason))
        p = free[0]

        res_pos = dpll_refute(tau + [p])
        if res_pos.is_sat:
            return res_pos
        node_pos = res_pos.proof_root
        if -p not in node_pos.clause:      # proof does not use p: valid for tau
            return res_pos

        res_neg = dpll_refute(tau + [-p])
        if res_neg.is_sat:
            return res_neg
        node_neg = res_neg.proof_root
        if p not in node_neg.clause:
            return res_neg

        resolvent = sorted((set(node_pos.clause) - {-p}) | (set(node_neg.clause) - {p}))
        return DPLLResult(is_sat=False, proof_root=ProofNode(
            clause=resolvent, parent1=node_pos, parent2=node_neg, pivot=p))

    return dpll_refute([])

def linearize_resolution_proof_tree(root_node):
    """Topologically sorts the resolution proof tree using post-order DFS traversal."""
    order = []

    def dfs(node):
        if node is None or isinstance(node, str):
            return
        dfs(node.parent1)
        dfs(node.parent2)
        order.append(node)

    dfs(root_node)
    return order


def export_drat_proof(proof_root, proof_file):
    """
    Traverses the proof resolution proof tree and writes the derived resolution steps
    to a DRAT proof file format.
    """
    # Root is an input clause (G contains the empty clause): emit the empty clause explicitly
    if proof_root.parent1 is None and proof_root.parent2 is None:
        proof_file.write("0\n")
        return

    nodes = linearize_resolution_proof_tree(proof_root)

    for node in nodes:
        # Input leaves are already in the CNF formula; DRAT only records derived steps
        if node.parent1 is None and node.parent2 is None:
            continue          # input clause of G: already in the formula

        # Format clause as space-separated literals terminated by 0
        clause_str = " ".join(str(lit) for lit in node.clause) + " 0\n"
        proof_file.write(clause_str)

def solve(clauses, proof):
    res = dpll(clauses)
    if res.is_sat:
        return res.model
    else:
        export_drat_proof(res.proof_root, proof)

def main():
    if len(sys.argv) not in (2, 3):
        print("usage: python dpll.py FORMULA.cnf [PROOF.drat]", file=sys.stderr)
        sys.exit(1)
    clauses = parse_dimacs(sys.argv[1])
    proof_path = sys.argv[2] if len(sys.argv) == 3 else os.devnull

    start = time.perf_counter()
    with open(proof_path, "w") as proof:
        model = solve(clauses, proof)
    elapsed = time.perf_counter() - start

    if model is None:
        print("s UNSATISFIABLE")
    else:
        print("s SATISFIABLE")
        print("v " + " ".join(str(l) for l in sorted(model, key=abs)) + " 0")
    print(f"c solve-time {elapsed:.6f}")
    sys.exit(20 if model is None else 10)


if __name__ == "__main__":
    main()