# MINIMUM MAXIMAL MATCHING on bipartite graphs of maximum degree 3 is NP-complete

The decision problem MINIMUM MAXIMAL MATCHING on bipartite graphs of maximum degree 3 is
NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: Garey and Johnson (1979), [GT10]; Yannakakis and Gavril (1980).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM MAXIMAL MATCHING belongs to NP on bipartite graphs of maximum degree 3](minimum-maximal-matching-bipartite-degre-2-2.md), and [SAT reduces to MINIMUM MAXIMAL MATCHING on bipartite graphs of maximum degree 3](sat-dec-poly-many-one-red-minimum-maxima.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.
