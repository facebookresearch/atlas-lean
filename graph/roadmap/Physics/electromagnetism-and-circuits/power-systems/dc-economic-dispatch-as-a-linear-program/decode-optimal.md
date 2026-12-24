# A decoded optimal LP point costs no more than any feasible dispatch

Consider a network with finitely many buses `v` and branches `e` (each with a tail and a head bus
and a real susceptance `b_e`), finitely many generators `g` placed at buses, a demand `d`, a
reference bus `r`, generator limits `p_min`, `p_max` and branch-flow limits `f_min`, `f_max`, and
cost coefficients `c`. Let `x` be any vector whose [LP objective](lp-objective.md) is at least that of every feasible
point of the [dispatch linear program](lp-matrix.md) (no feasibility assumption `x ≥ 0` or
`A x ≤ rhs` on `x` is needed for the cost inequality). Then the [cost](dispatch-cost.md) of its
[decoded generation](decode-generation.md) is at most the cost of every
[feasible dispatch](is-dispatch-feasible.md). The decoded dispatch is itself feasible
([decoding](decode-feasible.md)), so it is a minimum-cost dispatch.
