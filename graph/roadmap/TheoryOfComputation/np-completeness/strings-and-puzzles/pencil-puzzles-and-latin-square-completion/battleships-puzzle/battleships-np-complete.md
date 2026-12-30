# BATTLESHIPS is NP-complete

The BATTLESHIPS decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BATTLESHIPS belongs to NP](battleships-mem-np.md), and [SAT reduces to BATTLESHIPS](sat-dec-poly-many-one-red-battleships.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. Sevenster, "Battleships as decision problem", ICGA Journal 27 (2004), 142-149, doi:10.3233/ICG-2004-27303.
