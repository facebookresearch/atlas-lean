# EFFICIENT DOMINATION (PERFECT CODE) is NP-complete

The decision problem EFFICIENT
DOMINATION belongs to NP, and every decision problem in NP reduces to it by a polynomial-time
many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EFFICIENT DOMINATION (PERFECT CODE) belongs to NP](efficient-domination-mem-np.md), and [SAT reduces to EFFICIENT DOMINATION (PERFECT CODE)](sat-dec-poly-many-one-red-efficient-domi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), EFFICIENT DOMINATION; Derek G. Corneil and Yehoshua Perl, "Clustering and domination in perfect graphs" (1984) and the perfect-code literature.
