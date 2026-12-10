# The points $e(a, b)$ represent $(1/r)(\mathbb Z^g + \tau \mathbb Z^g)$ for the theta norm

For `τ ∈ 𝔖_g`, `r > 0` and `a, b ∈ ℤ^g`, the point `(1/r)(τa + b)` has the same theta norm as
`e(a', b') = (1/r)(τa' + b')` (`Siegel.torsionPoint`) for some `a', b' ∈ {0, …, r-1}^g`, namely the
residues of `a, b` modulo `r`: the two points differ by an element of `ℤ^g + τℤ^g`
(`Siegel.thetaNorm_add_lattice`). So the maximum of the theta norm over `(1/r)(ℤ^g + τℤ^g)` is its
maximum over the points `e(a, b)`. This does not say that distinct `a', b'` give distinct classes of
`Z_r(τ) = (1/r)(ℤ^g + τℤ^g) / (ℤ^g + τℤ^g)`; that identification, which would make a sum over
`Z_r(τ)` the sum over the points `e(a, b)`, is not proved here.
