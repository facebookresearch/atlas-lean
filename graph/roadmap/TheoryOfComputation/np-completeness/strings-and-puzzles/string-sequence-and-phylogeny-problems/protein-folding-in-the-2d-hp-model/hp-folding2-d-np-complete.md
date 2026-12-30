# PROTEIN FOLDING IN THE 2D HP MODEL is NP-complete

The decision problem [PROTEIN FOLDING IN THE HP MODEL](hp-folding-dec.md) in dimension $2$
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PROTEIN FOLDING IN THE 2D HP MODEL belongs to NP](hp-folding2-d-mem-np.md), and [SAT reduces to PROTEIN FOLDING IN THE 2D HP MODEL](sat-dec-poly-many-one-red-hp-folding2-d.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- P. Crescenzi, D. Goldman, C. Papadimitriou, A. Piccolboni, and M. Yannakakis, "On the complexity of protein folding", Journal of Computational Biology 5 (1998), 423-465, doi:10.1089/cmb.1998.5.423.
