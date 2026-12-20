# STEINER TREE IN GRAPHS (unit weights) for undirected path graphs is NP-complete

The STEINER TREE IN GRAPHS (unit weights) for undirected path graphs decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: an undirected path graph `G = (V, E)`, that is, the vertex intersection graph of a family of paths in an undirected tree, a set `R ⊆ V` of terminals and a positive integer `K`. Question: is there a subtree of `G` containing every vertex of `R` and having at most `K` edges?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STEINER TREE IN GRAPHS (unit weights) for undirected path graphs belongs to NP](steiner-tree-undirected-path-graphs-mem.md), and [SAT reduces to STEINER TREE IN GRAPHS (unit weights) for undirected path graphs](sat-dec-poly-many-one-red-steiner-tree-u.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The STEINER TREE IN GRAPHS (unit weights) for undirected path graphs decision problem](steiner-tree-undirected-path-graphs-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STEINER TREE IN GRAPHS (unit weights) for undirected path graphs belongs to NP](steiner-tree-undirected-path-graphs-mem.md)
- [SAT reduces to STEINER TREE IN GRAPHS (unit weights) for undirected path graphs](sat-dec-poly-many-one-red-steiner-tree-u.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND12] STEINER TREE IN GRAPHS (the parent problem).
- C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200, doi:10.1016/j.dam.2021.05.021 (arXiv:2104.14395), Section 4, Corollary 5 ("STEINER TREE is NP-complete when restricted to undirected path graphs of diameter at most 3"), and Table 1 (STEINER TREE on UNDIRECTED PATH graphs: N Thm. 4).
