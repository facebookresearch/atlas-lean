# Linear Gap

A strict integrality gap at level `t` for the affine objective `f = f₀ + ∑ᵢ fᵢ xᵢ` under the
constraints `g`: some vertex satisfies every constraint, and some `y` with
`ConstrainedFeasible t g y` has `f₀ · y_∅ + ∑ᵢ fᵢ · y_{i} < f(x_I)` for every feasible vertex
`I`. With `t = 0` and no constraints every slope `fᵢ` must be zero: there the moment cutoff
`2(t+d)` of Definition 1 of Math. Oper. Res. 42(1) (2017), numbered as in arXiv:1510.01891v1,
is zero, so only `y_∅` is available.
