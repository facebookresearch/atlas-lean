# MINIMUM COVER with sets of size at most 3 is NP-complete

The decision problem MINIMUM COVER with sets of size at most 3 is NP-complete: it belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [SP5]; Karp (1972).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM COVER belongs to NP for sets of size at most 3](minimum-cover-set-size-at-most-three-mem.md), and [SAT reduces to MINIMUM COVER for sets of size at most 3](sat-dec-poly-many-one-red-minimum-cover.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.
