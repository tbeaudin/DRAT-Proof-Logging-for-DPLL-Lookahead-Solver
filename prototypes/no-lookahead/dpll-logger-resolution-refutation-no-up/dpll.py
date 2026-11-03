#!/usr/bin/env python3
"""
DPLL logger: resolution refutation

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

"""
    Given a formula G and a non-failing partial assignment tau, the solver either extends tau to a satisfying assignment for G or 
    produces a resolution proof of a clause C from G such that C | tau is the empty clause. At the top level, tau is empty, so 
    a resolution proof of the empty clause is produced from G if G is UNSAT. 
"""
def dpll(G):
    # Variables are branched on in this fixed order, so tau always assigns exactly all_vars[:len(tau)]
    all_vars = sorted({abs(lit) for clause in G for lit in clause})
    # Mirrors tau as a set; updated in place around each recursive call
    tau_set = set()

    def dpll_refute(tau):
        """
        Runs DPLL on formula G under assignment tau.
        Returns DPLLResult with model if SAT, or resolution proof tree if UNSAT.
        """

        # Check for empty/falsified clauses under current assignment tau
        for original_clause in G:
            # A clause is satisfied if any literal is in tau
            if any(lit in tau_set for lit in original_clause):
                continue
            # A clause is falsified if ALL its literals are falsified by tau
            if all(-lit in tau_set for lit in original_clause):
                # Base Case: Falsified clause in G forms a leaf node
                leaf_node = ProofNode(clause=original_clause)
                return DPLLResult(is_sat=False, proof_root=leaf_node)

        if len(tau) == len(all_vars):
            return DPLLResult(is_sat=True, model=list(tau))

        # Pick the next unassigned variable to branch on
        p = all_vars[len(tau)]

        # Branch 1: tau U {p}
        tau_set.add(p)
        res_pos = dpll_refute(tau + [p])
        tau_set.discard(p)
        if res_pos.is_sat:
            return res_pos

        node_pos = res_pos.proof_root
        assert node_pos is not None

        # node_pos.clause | tau can only be either empty or ~p
        # If the sub-proof doesn't use ~p, it's valid for tau alone
        if -p not in node_pos.clause:
            return res_pos

        # Branch 2: tau U {-p}
        tau_set.add(-p)
        res_neg = dpll_refute(tau + [-p])
        tau_set.discard(-p)
        if res_neg.is_sat:
            return res_neg

        node_neg = res_neg.proof_root
        assert node_neg is not None

        # node_neg.clause | tau can only be either empty or p
        # If the sub-proof doesn't use p, it's valid for tau alone
        if p not in node_neg.clause:
            return res_neg

        # Derive resolvent clause: (C_pos \ {-p}) U (C_neg \ {p})
        c_pos = set(node_pos.clause) - {-p}
        c_neg = set(node_neg.clause) - {p}
        resolvent = sorted(c_pos | c_neg)

        # Merge proof trees on pivot p
        merged_node = ProofNode(
            clause=resolvent,
            parent1=node_pos,
            parent2=node_neg,
            pivot=p
        )

        return DPLLResult(is_sat=False, proof_root=merged_node)

    return dpll_refute([])

def linearize_resolution_proof_tree(root_node):
    """Topologically sorts the resolution proof tree using post-order DFS traversal."""
    order = []

    def dfs(node):
        if node is None:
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
            continue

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