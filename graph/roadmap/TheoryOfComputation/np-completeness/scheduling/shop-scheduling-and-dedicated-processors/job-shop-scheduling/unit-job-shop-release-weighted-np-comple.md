# TWO-PROCESSOR UNIT-TIME JOB SHOP WITH RELEASE DATES, WEIGHTED COMPLETION TIME is NP-complete

The decision problem TWO-PROCESSOR UNIT-TIME JOB SHOP WITH RELEASE DATES, WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [J2|p_ij=1;r_j|Σw_jC_j belongs to NP](unit-job-shop-release-weighted-mem-np.md), and [SAT reduces to J2|p_ij=1;r_j|Σw_jC_j](sat-dec-poly-many-one-red-unit-job-shop.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- V. G. Timkovsky, "Is a unit-time job shop not easier than identical parallel machines?", Discrete Applied Mathematics 85 (1998), 149-162, doi:10.1016/S0166-218X(98)00032-8.
- recorded in P. Brucker and S. Knust, "Complexity results for scheduling problems", table "Job-shop problems without preemption" (minimal NP-hard in the strong sense).
