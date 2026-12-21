# STEINER TREE IN GRAPHS (unit weights) on comparability graphs is NP-complete

The STEINER TREE IN GRAPHS (unit weights) on comparability graphs decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a comparability graph `G = (V, E)` with weight `w(e) = 1` for each `e ∈ E`, a subset `R ⊆ V`, and a positive integer bound `B`. Question: is there a subtree of `G` that includes all the vertices of `R` and such that the sum of the weights of the edges in the subtree (its number of edges) is no more than `B`?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STEINER TREE IN GRAPHS (unit weights) on comparability graphs belongs to NP](steiner-tree-comparability-mem-np.md), and [SAT reduces to STEINER TREE IN GRAPHS (unit weights) on comparability graphs](sat-dec-poly-many-one-red-steiner-tree-c-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The STEINER TREE IN GRAPHS (unit weights) on comparability graphs decision problem](steiner-tree-comparability-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STEINER TREE IN GRAPHS (unit weights) on comparability graphs belongs to NP](steiner-tree-comparability-mem-np.md)
- [SAT reduces to STEINER TREE IN GRAPHS (unit weights) on comparability graphs](sat-dec-poly-many-one-red-steiner-tree-c-4.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND12] STEINER TREE IN GRAPHS, comment ("Remains NP-complete if all edge weights are equal, even if G is a bipartite graph having no edges joining two vertices in R or two vertices in V-R [Berlekamp, 1976]").
- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6(3) (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (comparability graphs, unweighted STEINER TREE IN GRAPHS: NP-complete, citing Garey and Johnson).
- H. Müller and A. Brandstädt, "The NP-completeness of Steiner tree and dominating set for chordal bipartite graphs", Theoretical Computer Science 53(2-3) (1987), 257-265, doi:10.1016/0304-3975(87)90067-3.
