# Coefficientwise bound for `L(f ⊗ χ, s) / L(f ⊗ λ, s)`

Let `D` be a fundamental
discriminant with Kronecker symbol `χ(n) = (D/n)`, and let `γ`, `η` be completely multiplicative
with `|γ(p)| ≤ 1` and `|η(p)| ≤ 1` at every prime `p`. Then the Dirichlet series `G(s)`, the
product of `∑_n |μ(n)| γ(n) √n n^{-s}`, `∑_n χ(n) γ(n) √n n^{-s}` and the same two series for `η`
(`twistedFactorCoeff`), formally the Euler product

$$\prod_p \frac{(1 + \gamma(p) p^{1/2-s})(1 + \eta(p) p^{1/2-s})}
  {(1 - \chi(p)\gamma(p) p^{1/2-s})(1 - \chi(p)\eta(p) p^{1/2-s})},$$

is dominated, coefficient by coefficient, by the square of `∑_n √n ν_D(n) n^{-s}`
(`dedekindZetaQuotientCoeff`), `ν_D = |μ| ⋆ χ` (`MetaMathlibExt.AbsMoebiusKronecker.nu`).

For a normalized newform `f` of weight two with trivial nebentypus and level prime to `D`,
Oesterlé applies this with `G = L(f ⊗ χ, s) / L(f ⊗ λ, s)`: the second half of condition (C1) of
his form of Goldfeld's criterion. For `D ≠ 1` and `K = ℚ(√D)`, `ζ_K(s) = ζ(s) L(s, χ)` makes
`∑_n √n ν_D(n) n^{-s}` the series `ζ_K(s - 1/2)/ζ(2s - 1)` (Oesterlé §1.1 and (1.3.2), stated
there for imaginary `K`); this declaration does not prove that identification, the Euler product
of `G`, or its identification with `L(f ⊗ χ, s)/L(f ⊗ λ, s)`.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, condition (C1) of §3 and §4.1, Proposition 2.
