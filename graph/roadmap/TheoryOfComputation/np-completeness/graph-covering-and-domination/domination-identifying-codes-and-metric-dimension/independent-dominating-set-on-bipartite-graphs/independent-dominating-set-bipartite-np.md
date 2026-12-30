# INDEPENDENT DOMINATING SET on bipartite graphs is NP-complete

The decision problem INDEPENDENT DOMINATING SET on bipartite graphs belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDEPENDENT DOMINATING SET on bipartite graphs belongs to NP](independent-dominating-set-bipartite-mem.md), and [SAT reduces to INDEPENDENT DOMINATING SET on bipartite graphs](sat-dec-poly-many-one-red-independent-do.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- D. G. Corneil and Y. Perl, "Clustering and domination in perfect graphs", Discrete Applied Mathematics 9(1) (1984), 27-39, doi:10.1016/0166-218X(84)90088-X.
- ISGCI, Information System on Graph Classes and their Inclusions, class bipartite (gc_69, https://www.graphclasses.org/classes/gc_69.html), problem Independent dominating set.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET.
