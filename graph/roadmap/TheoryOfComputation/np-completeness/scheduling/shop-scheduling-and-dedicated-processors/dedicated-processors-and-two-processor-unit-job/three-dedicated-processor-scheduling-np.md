# 3-DEDICATED PROCESSOR SCHEDULING is NP-complete

The decision problem 3-DEDICATED PROCESSOR SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-DEDICATED PROCESSOR SCHEDULING belongs to NP](three-dedicated-processor-scheduling-mem.md), and [SAT reduces to 3-DEDICATED PROCESSOR SCHEDULING](sat-dec-poly-many-one-red-three-dedicate.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- J. A. Hoogeveen, S. L. van de Velde and B. Veltman, "Complexity of scheduling multiprocessor tasks with prespecified processor allocations", Discrete Applied Mathematics 55 (1994), 259-272, doi:10.1016/0166-218X(94)90012-4, Theorem 2.3.
- J. Błażewicz, P. Dell'Olmo, M. Drozdowski and M. G. Speranza, "Scheduling multiprocessor tasks on three dedicated processors", Information Processing Letters 41 (1992), 275-280, doi:10.1016/0020-0190(92)90172-R.
- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, entry MINIMUM 3-DEDICATED PROCESSOR SCHEDULING.
