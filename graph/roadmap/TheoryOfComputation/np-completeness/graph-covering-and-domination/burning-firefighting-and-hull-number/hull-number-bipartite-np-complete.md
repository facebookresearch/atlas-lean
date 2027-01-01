# HULL NUMBER is NP-complete on bipartite graphs

The decision problem HULL NUMBER on bipartite graphs belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HULL NUMBER belongs to NP on bipartite graphs](hull-number-bipartite-mem-np.md), and [SAT reduces to HULL NUMBER on bipartite graphs](sat-dec-poly-many-one-red-hull-number-bi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- J. Araujo, V. Campos, F. Giroire, L. Sampaio and R. Soares, "On the hull number of some graph classes", Electronic Notes in Discrete Mathematics 38 (2011), 49-55, doi:10.1016/j.endm.2011.09.009.
- M. C. Dourado, J. G. Gimbel, J. Kratochvíl, F. Protti and J. L. Szwarcfiter, "On the computation of the hull number of a graph", Discrete Mathematics 309 (2009), 5668-5674, doi:10.1016/j.disc.2008.04.020 (general graphs).
