# SHORTEST TOTAL PATH LENGTH SPANNING TREE is NP-complete

The SHORTEST TOTAL PATH LENGTH SPANNING TREE decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a graph `G = (V, E)` and an integer bound `B ∈ ℤ⁺`. Question: is there a spanning tree `T` for `G` such that the sum, over all pairs of vertices `u, v ∈ V`, of the length of the path in `T` from `u` to `v` is no more than `B`?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SHORTEST TOTAL PATH LENGTH SPANNING TREE belongs to NP](shortest-total-path-length-spanning-tree-4-2.md), and [SAT reduces to SHORTEST TOTAL PATH LENGTH SPANNING TREE](sat-dec-poly-many-one-red-shortest-total.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The SHORTEST TOTAL PATH LENGTH SPANNING TREE decision problem](shortest-total-path-length-spanning-tree-3.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SHORTEST TOTAL PATH LENGTH SPANNING TREE belongs to NP](shortest-total-path-length-spanning-tree-4-2.md)
- [SAT reduces to SHORTEST TOTAL PATH LENGTH SPANNING TREE](sat-dec-poly-many-one-red-shortest-total.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND3] SHORTEST TOTAL PATH LENGTH SPANNING TREE.
- D. S. Johnson, J. K. Lenstra, and A. H. G. Rinnooy Kan, "The complexity of the network design problem", Networks 8 (1978), 279-285, doi:10.1002/net.3230080402.
