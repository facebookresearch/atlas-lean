# K-SPANNING TREE is NP-complete

The decision problem K-SPANNING TREE is NP-complete: it belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Source: Crescenzi and Kann, MINIMUM K-SPANNING TREE; Ravi, Sundaram, Marathe, Rosenkrantz, and
Ravi (1996), Theorem 2.1.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [K-SPANNING TREE belongs to NP](k-spanning-tree-mem-np.md), and [SAT reduces to K-SPANNING TREE](sat-dec-poly-many-one-red-k-spanning-tre.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.
