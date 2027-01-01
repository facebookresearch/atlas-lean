# k-CAPACITATED TREE PARTITION is NP-complete

The decision problem k-CAPACITATED TREE PARTITION is NP-complete: it belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Crescenzi and Kann, MINIMUM K-CAPACITATED TREE PARTITION; Imielińska, Kalantari and
Khachiyan (1993), as recorded by Goemans and Williamson (1995).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [k-CAPACITATED TREE PARTITION belongs to NP](k-capacitated-tree-partition-mem-np.md), and [SAT reduces to k-CAPACITATED TREE PARTITION](sat-dec-poly-many-one-red-k-capacitated.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.
