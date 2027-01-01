# MINIMUM k-CUT is NP-complete

The decision problem MINIMUM k-CUT belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM k-CUT belongs to NP](minimum-kcut-mem-np.md), and [SAT reduces to MINIMUM k-CUT](sat-dec-poly-many-one-red-minimum-kcut.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- O. Goldschmidt and D. S. Hochbaum, "A polynomial algorithm for the k-cut problem for fixed k", Mathematics of Operations Research 19 (1994), 24-37, doi:10.1287/moor.19.1.24.
