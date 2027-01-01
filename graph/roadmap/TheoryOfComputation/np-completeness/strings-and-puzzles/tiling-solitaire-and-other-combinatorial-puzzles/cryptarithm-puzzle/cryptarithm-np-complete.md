# CRYPTARITHM is NP-complete

The CRYPTARITHM decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CRYPTARITHM belongs to NP](cryptarithm-mem-np.md), and [SAT reduces to CRYPTARITHM](sat-dec-poly-many-one-red-cryptarithm.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- D. Eppstein, "On the NP-completeness of cryptarithms", ACM SIGACT News 18(3) (1987), 38-40, doi:10.1145/24658.24662.
