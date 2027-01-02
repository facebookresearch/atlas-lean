# COUPLED TASK SCHEDULING is NP-complete

The decision problem COUPLED TASK SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COUPLED-TASK SCHEDULING belongs to NP](coupled-task-scheduling-mem-np.md), and [SAT reduces to COUPLED-TASK SCHEDULING](sat-dec-poly-many-one-red-coupled-task-s.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- A. J. Orman and C. N. Potts, "On the complexity of coupled-task scheduling", Discrete Applied Mathematics 72 (1997), 141-154, doi:10.1016/S0166-218X(96)00041-8.
