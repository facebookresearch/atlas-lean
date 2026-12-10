# Coefficientwise bound for `L(f, s) L(f ⊗ λ, s)`

Let `c`, `c'` be completely multiplicative
with `|c(p)| ≤ 1` and `|c'(p)| ≤ 1` at every prime `p`. Then the Dirichlet series

$$\Psi(s) = \Bigl(\sum_m c(m)\, m \cdot m^{-2s}\Bigr)\Bigl(\sum_m c'(m)\, m \cdot m^{-2s}\Bigr)
  = \prod_p \frac{1}{(1 - c(p) p^{1-2s})(1 - c'(p) p^{1-2s})}$$

is dominated, coefficient by coefficient, by `ζ(2s - 1)² = (∑_m m · m^{-2s})²`: for every `n`,
the absolute value of the `n`-th coefficient of `Ψ`, `(sqCoeff c ⍟ sqCoeff c') n`, is at most
`(sqWeight ⍟ sqWeight) n`.

For a normalized newform `f` of weight two and level `N` with trivial nebentypus, `Ψ` is
`L(f, s) L(f ⊗ λ, s)`, `λ` being completely multiplicative with `λ(p) = -1`, for the following
choice at every prime `p`. At `p ∤ N`, `c(p) = α_p²` and `c'(p) = β_p²` for the Satake parameters
`α_p`, `β_p` of `f` at `p`, of absolute value `1`. At `p ∣ N`, where the local factor of `L(f, s)`
is `(1 - a_p p^{-s})^{-1}` with `|a_p| ≤ 1`, `c(p) = a_p²/p` and `c'(p) = 0`, so that the local
factor of `Ψ` is `(1 - a_p² p^{-2s})^{-1}`. This is the first half of condition (C1) of Oesterlé's
form of Goldfeld's criterion. This declaration proves only the coefficient bound; the Euler product
of `Ψ` and its identification with `L(f, s) L(f ⊗ λ, s)` are not proved here.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, condition (C1) of §3 and §4.1, Proposition 2.
