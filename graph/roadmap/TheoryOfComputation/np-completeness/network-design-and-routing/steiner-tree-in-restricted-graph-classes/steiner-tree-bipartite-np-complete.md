# STEINER TREE IN GRAPHS with unit weights on bipartite graphs is NP-complete

The STEINER TREE IN GRAPHS with unit weights on bipartite graphs decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a bipartite graph `G = (V, E)`, a subset `R ⊆ V` of terminals, and a positive integer `K`. Question: is there a subtree of `G` that includes all the vertices of `R` and has at most `K` edges?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STEINER TREE IN GRAPHS with unit weights on bipartite graphs belongs to NP](steiner-tree-bipartite-mem-np.md), and [SAT reduces to STEINER TREE IN GRAPHS with unit weights on bipartite graphs](sat-dec-poly-many-one-red-steiner-tree-b.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The STEINER TREE IN GRAPHS with unit weights on bipartite graphs decision problem](steiner-tree-bipartite-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STEINER TREE IN GRAPHS with unit weights on bipartite graphs belongs to NP](steiner-tree-bipartite-mem-np.md)
- [SAT reduces to STEINER TREE IN GRAPHS with unit weights on bipartite graphs](sat-dec-poly-many-one-red-steiner-tree-b.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND12] STEINER TREE IN GRAPHS, comment (attributed there to Berlekamp, 1976).
- H. Müller and A. Brandstädt, "The NP-completeness of Steiner tree and dominating set for chordal bipartite graphs", Theoretical Computer Science 53 (1987), 257-265, doi:10.1016/0304-3975(87)90067-3.
- C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021, Table 1.
