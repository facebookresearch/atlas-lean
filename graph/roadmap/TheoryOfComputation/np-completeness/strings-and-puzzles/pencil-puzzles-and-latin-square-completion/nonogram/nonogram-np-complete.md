# NONOGRAM is NP-complete

The NONOGRAM decision problem belongs to NP, and every decision
problem in NP reduces to NONOGRAM by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NONOGRAM belongs to NP](nonogram-mem-np.md), and [SAT reduces to NONOGRAM](sat-dec-poly-many-one-red-nonogram.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Nobuhisa Ueda and Tadaaki Nagao, "NP-completeness results for nonogram via parsimonious reductions" (1996).
