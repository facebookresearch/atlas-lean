# MAXIMUM INDUCED MATCHING is NP-complete

The MAXIMUM INDUCED MATCHING decision problem
belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one
reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM INDUCED MATCHING belongs to NP](maximum-induced-matching-mem-np.md), and [SAT reduces to MAXIMUM INDUCED MATCHING](sat-dec-poly-many-one-red-maximum-induce-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Larry J. Stockmeyer and Vijay V. Vazirani, "NP-completeness of some generalizations of the maximum matching problem", Information Processing Letters 15 (1982), 14-19; Kathie Cameron, "Induced matchings", Discrete Applied Mathematics 24 (1989), 97-102 (NP-completeness for bipartite graphs, polynomial for chordal graphs).
