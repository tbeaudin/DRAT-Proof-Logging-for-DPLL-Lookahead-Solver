class ProofNode:
    """Represents a node in the DAG resolution proof graph."""
    def __init__(self, clause, parent1=None, parent2=None, pivot=None):
        # Clauses as tuples is awkward
        self.clause = tuple(sorted(set(clause))) 
        self.parent1 = parent1
        self.parent2 = parent2
        self.pivot = pivot


class DPLLResult:
    def __init__(self, is_sat, model=None, proof_root=None):
        self.is_sat = is_sat
        self.model = model        # List of true literals if SAT
        self.proof_root = proof_root  # Root ProofNode if UNSAT

# How should formulae be represented?
def dpll_refute(G, tau) -> DPLLResult:
    """
    Runs DPLL on formula G under assignment tau.
    Returns DPLLResult with model if SAT, or proof DAG root if UNSAT.
    """

    tau_set = set(tau)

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

    # Collect all unassigned variables remaining in G
    assigned_vars = {abs(lit) for lit in tau}
    all_vars = {abs(lit) for clause in G for lit in clause}
    unassigned = list(all_vars - assigned_vars)

    if not unassigned:
        return DPLLResult(is_sat=True, model=list(tau))

    # Pick a variable to branch on
    p = unassigned[0]

    # Branch 1: tau U {p}
    res_pos = dpll_refute(G, tau + [p])
    if res_pos.is_sat:
        return res_pos

    node_pos = res_pos.proof_root
    assert node_pos is not None
    
    # If the sub-proof doesn't use ~p, it's valid for tau alone
    if -p not in node_pos.clause:
        return res_pos

    # Branch 2: tau U {-p}
    res_neg = dpll_refute(G, tau + [-p])
    if res_neg.is_sat:
        return res_neg

    node_neg = res_neg.proof_root
    assert node_neg is not None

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

