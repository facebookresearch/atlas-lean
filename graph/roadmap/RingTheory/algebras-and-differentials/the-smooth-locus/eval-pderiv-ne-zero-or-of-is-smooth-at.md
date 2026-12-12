# A plane curve is not smooth where both partial derivatives vanish

Let `k` be a field,
`f ∈ k[x, y]` a nonzero polynomial (with `x = X 0`, `y = X 1`), `S = k[x, y] / (f)`, and `q` the
prime of `S` at the `k`-rational point `p = (a, b)`, that is, the prime whose preimage in
`k[x, y]` is `(x - a, y - b)`. If `S` is smooth over `k` at `q`, then `∂f/∂x (p) ≠ 0` or
`∂f/∂y (p) ≠ 0`.

This is the direct direction of the Jacobian criterion for a plane curve, at a rational point over
a field; together with `MvPolynomial.isSmoothAt_planeCurve_of_pderiv_notMem` it
characterizes the smooth rational points of a plane curve.
