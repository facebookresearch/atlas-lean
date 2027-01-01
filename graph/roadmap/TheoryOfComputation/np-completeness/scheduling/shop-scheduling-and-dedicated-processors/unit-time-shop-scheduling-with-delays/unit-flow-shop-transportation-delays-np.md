# TWO-MACHINE UNIT-TIME FLOW SHOP WITH TRANSPORTATION DELAYS, MAKESPAN is NP-complete

The decision problem TWO-MACHINE UNIT-TIME FLOW SHOP WITH TRANSPORTATION DELAYS, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FLOW SHOP WITH TRANSPORTATION DELAYS `F2|p_ij=1;t_i|C_max` belongs to NP](unit-flow-shop-transportation-delays-mem.md), and [SAT reduces to FLOW SHOP WITH TRANSPORTATION DELAYS `F2|p_ij=1;t_i|C_max`](sat-dec-poly-many-one-red-unit-flow-shop-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- W. Yu, H. Hoogeveen and J. K. Lenstra, "Minimizing makespan in a two-machine flow shop with delays and unit-time operations is NP-hard", Journal of Scheduling 7 (2004), 333-348, doi:10.1023/B:JOSH.0000036858.59787.c2.
- W. Yu, *The two-machine flow shop problem with delays and the one-machine total tardiness problem*, PhD thesis, Technische Universiteit Eindhoven (1996).
