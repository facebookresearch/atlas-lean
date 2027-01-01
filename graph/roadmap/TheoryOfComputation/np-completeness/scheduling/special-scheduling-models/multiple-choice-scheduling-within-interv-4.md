# MULTIPLE-CHOICE SCHEDULING WITHIN INTERVALS is NP-complete

The decision problem MULTIPLE-CHOICE SCHEDULING WITHIN INTERVALS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPLE CHOICE SCHEDULING WITHIN INTERVALS belongs to NP](multiple-choice-scheduling-within-interv-4-2.md), and [3SAT reduces to MULTIPLE CHOICE SCHEDULING WITHIN INTERVALS](sat3-dec-poly-many-one-red-multiple-choi.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 4 (1983), 189-203, doi:10.1016/0196-6774(83)90045-7, problem [1] MULTIPLE CHOICE SCHEDULING WITHIN INTERVALS (the problem, credited to Simons and Sipser, transformation from 3SAT).
- B. Simons and M. Sipser, "On scheduling unit-length jobs with multiple release time/deadline intervals", Operations Research 32 (1984), 80-88, doi:10.1287/opre.32.1.80.
