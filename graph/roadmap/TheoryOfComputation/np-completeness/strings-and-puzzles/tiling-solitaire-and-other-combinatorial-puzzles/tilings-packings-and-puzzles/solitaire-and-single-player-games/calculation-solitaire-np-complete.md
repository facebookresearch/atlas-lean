# GENERALIZED CALCULATION SOLITAIRE is NP-complete

The decision problem GENERALIZED CALCULATION SOLITAIRE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GENERALIZED CALCULATION SOLITAIRE belongs to NP](calculation-solitaire-mem-np.md), and [SAT reduces to GENERALIZED CALCULATION SOLITAIRE](sat-dec-poly-many-one-red-calculation-so.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- C. Iwamoto and T. Ide, "Calculation Solitaire is NP-complete", IEICE Transactions on Information and Systems E106-D (2023), 328-332, doi:10.1587/transinf.2022FCL0002, Theorem 1.
