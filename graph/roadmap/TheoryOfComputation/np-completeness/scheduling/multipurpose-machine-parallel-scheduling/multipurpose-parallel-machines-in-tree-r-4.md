# MPM PARALLEL MACHINES `PMPM|intree; p_i = 1; r_i|C_max` is NP-complete

The decision problem MPM PARALLEL MACHINES `PMPM|intree; p_i = 1; r_i|C_max` is NP-complete: it
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Brucker, Garey and Johnson (1977); Brucker and Knust, *Complexity results for scheduling
problems*.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MPM PARALLEL MACHINES `PMPM|intree; p_i = 1; r_i|C_max` belongs to NP](multipurpose-parallel-machines-in-tree-r-4-2.md), and [SAT reduces to MPM PARALLEL MACHINES `PMPM|intree; p_i = 1; r_i|C_max`](sat-dec-poly-many-one-red-multipurpose-p.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.
