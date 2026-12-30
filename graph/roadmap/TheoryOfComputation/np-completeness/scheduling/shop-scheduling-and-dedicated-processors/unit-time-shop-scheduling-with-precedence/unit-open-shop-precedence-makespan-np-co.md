# UNIT-TIME OPEN SHOP WITH PRECEDENCE, MAKESPAN is NP-complete

The decision problem UNIT-TIME OPEN SHOP WITH PRECEDENCE, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OPEN SHOP O|p_ij=1;prec|Cmax belongs to NP](unit-open-shop-precedence-makespan-mem-n.md), and [SAT reduces to OPEN SHOP O|p_ij=1;prec|Cmax](sat-dec-poly-many-one-red-unit-open-shop-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- P. Brucker and S. Knust, *Complexity results for scheduling problems*, classification tables (class "Open-shop problems without preemption", minimal NP-hard entry `O | p_ij = 1; prec | C_max`, NP-hard in the strong sense, credited to Timkovsky (2003)).
- V. G. Timkovsky, "Identical parallel machines vs. unit-time shops and preemptions vs. chains in scheduling complexity", European Journal of Operational Research 149(2) (2003), 355-376, doi:10.1016/S0377-2217(02)00767-1.
