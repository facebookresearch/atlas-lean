# STEINER TREE IN GRAPHS (unit weights) for line graphs is NP-complete

The STEINER TREE IN GRAPHS (unit weights) for line graphs decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a graph `G = (V, E)` that is an edge (line) graph, a subset `R ⊆ V`, and a positive integer `K`. Question: is there a subtree of `G` that includes all the vertices of `R` and has at most `K` edges?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STEINER TREE IN GRAPHS with unit weights belongs to NP for line graphs](steiner-tree-line-graphs-mem-np.md), and [SAT reduces to STEINER TREE IN GRAPHS with unit weights for line graphs](sat-dec-poly-many-one-red-steiner-tree-l.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The STEINER TREE IN GRAPHS (unit weights) for line graphs decision problem](steiner-tree-line-graphs-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STEINER TREE IN GRAPHS with unit weights belongs to NP for line graphs](steiner-tree-line-graphs-mem-np.md)
- [SAT reduces to STEINER TREE IN GRAPHS with unit weights for line graphs](sat-dec-poly-many-one-red-steiner-tree-l.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND12] STEINER TREE IN GRAPHS.
- D. S. Johnson, "The NP-completeness column: an ongoing guide" (sixteenth edition), Journal of Algorithms 6 (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (row "Edge (or Line)", column "StTree" for (unweighted) STEINER TREE IN GRAPHS: "N [70]", reference [70] being a private communication of A. Schaffer).
- H. L. Bodlaender, N. Brettell, M. Johnson, G. Paesani, D. Paulusma and E. J. van Leeuwen, "Steiner trees for hereditary graph classes: a treewidth perspective", Theoretical Computer Science 867 (2021), 30-39, doi:10.1016/j.tcs.2021.03.012 (Lemma 8 and Observation 1).
