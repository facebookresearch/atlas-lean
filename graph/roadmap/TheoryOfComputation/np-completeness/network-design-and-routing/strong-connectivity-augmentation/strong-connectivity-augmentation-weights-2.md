# STRONG CONNECTIVITY AUGMENTATION with weights 1 or 2 and no arcs is NP-complete

The STRONG CONNECTIVITY AUGMENTATION with weights 1 or 2 and no arcs decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a directed graph `G = (V, A)` with `A` empty, a weight `w(u, v) ∈ {1, 2}` for each ordered pair `(u, v) ∈ V × V`, and a positive integer `B`. Question: is there a set `A'` of ordered pairs of vertices from `V` such that `∑_{a ∈ A'} w(a) ≤ B` and the graph `G' = (V, A ∪ A')` is strongly connected?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STRONG CONNECTIVITY AUGMENTATION with weights 1 or 2 and no arcs belongs to NP](strong-connectivity-augmentation-weights-2-2.md), and [SAT reduces to STRONG CONNECTIVITY AUGMENTATION with weights 1 or 2 and no arcs](sat-dec-poly-many-one-red-strong-connect-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The STRONG CONNECTIVITY AUGMENTATION with weights 1 or 2 and no arcs decision problem](strong-connectivity-augmentation-weights.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STRONG CONNECTIVITY AUGMENTATION with weights 1 or 2 and no arcs belongs to NP](strong-connectivity-augmentation-weights-2-2.md)
- [SAT reduces to STRONG CONNECTIVITY AUGMENTATION with weights 1 or 2 and no arcs](sat-dec-poly-many-one-red-strong-connect-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND19] STRONG CONNECTIVITY AUGMENTATION, comment on p. 211 ("Remains NP-complete if all weights are either 1 or 2 and A is empty").
- K. P. Eswaran and R. E. Tarjan, "Augmentation problems", SIAM Journal on Computing 5 (1976), 653-665, doi:10.1137/0205044.
