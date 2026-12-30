# BICLIQUE EDGE COVER is NP-complete

The biclique edge cover decision problem belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BICLIQUE EDGE COVER belongs to NP](biclique-edge-cover-mem-np.md), and [SAT reduces to BICLIQUE EDGE COVER](sat-dec-poly-many-one-red-biclique-edge.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), BICLIQUE COVER.
