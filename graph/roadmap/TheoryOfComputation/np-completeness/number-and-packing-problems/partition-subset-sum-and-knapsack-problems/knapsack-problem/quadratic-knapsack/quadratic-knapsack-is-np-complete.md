# QUADRATIC KNAPSACK is NP-complete

The decision problem [QUADRATIC KNAPSACK](quadratic-knapsack-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [QUADRATIC KNAPSACK belongs to NP](quadratic-knapsack-mem-np.md), and [SAT reduces to QUADRATIC KNAPSACK](sat-dec-poly-many-one-red-quadratic-knap.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- G. Gallo, P. L. Hammer and B. Simeone, "Quadratic knapsack problems", Mathematical Programming Study 12 (1980), 132-149, doi:10.1007/BFb0120892.
- L. Galli, S. Martello and P. Toth, "The quadratic knapsack problem", European Journal of Operational Research 326 (2025), 1-12, doi:10.1016/j.ejor.2024.12.032 (Section 2).
