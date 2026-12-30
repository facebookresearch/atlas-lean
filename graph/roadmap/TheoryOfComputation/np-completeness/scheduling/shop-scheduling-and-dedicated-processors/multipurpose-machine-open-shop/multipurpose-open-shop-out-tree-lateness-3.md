# MPM OPEN SHOP, OUT-TREE, MAXIMUM LATENESS (OMPM|outtree; p_ij = 1|L_max) is NP-complete

The decision problem MPM OPEN SHOP, OUT-TREE, MAXIMUM LATENESS (OMPM|outtree; p_ij = 1|L_max) is
NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: Brucker, Garey and Johnson (1977), via the case of one stage `{M_1, …, M_m}`; Timkovsky
(2003), as recorded in the Brucker-Knust classification; Brucker (2007), Chapter 10 (model).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`OMPM|outtree; p_ij = 1|L_max` belongs to NP](multipurpose-open-shop-out-tree-lateness-3-2.md), and [SAT reduces to `OMPM|outtree; p_ij = 1|L_max`](sat-dec-poly-many-one-red-multipurpose-o.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.
