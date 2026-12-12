# Bounding `J(U*)` by a dominating Dirichlet series

**Bounding `J(U*)` by a dominating Dirichlet series.** Let `d, M > 0`, put
`γ(s) = M^s Γ(s)²`, and for `σ > 1/2` and `x > 0` let

$$K(x) = \int_{\sigma-i\infty}^{\sigma+i\infty} d^{s-1/2}\gamma(s+\tfrac12)\,x^{-s}
  (s-\tfrac12)^{-3}\,\frac{ds}{2\pi i}.$$

Then:
1. (3.4.1) for every Dirichlet series `Ψ = L(ψ, ·)`, every function `H` and every `σ`, the integral
   `∫_{σ+1/2} d^{s-1} γ(s) Ψ(s) H(s) (s-1)^{-3} ds/(2πi)` of Oesterlé's fundamental identity equals
   `∫_σ d^{s-1/2} γ(s+1/2) Ψ(s+1/2) H(s+1/2) (s-1/2)^{-3} ds/(2πi)`;
2. `K(x)` is real and nonnegative for every `x > 0`;
3. (3.4.2) if `σ > 1/2`, `Ψ(s+1/2) H(s+1/2) = Σ c_n n^{-s}` on the line `Re s = σ`, and `φ_n` are
   real numbers with `|c_n| ≤ φ_n` and `Σ φ_n n^{-σ}` absolutely convergent, then
   `∫_σ d^{s-1/2} γ(s+1/2) φ(s) (s-1/2)^{-3} ds/(2πi)`, where `φ(s) = Σ φ_n n^{-s}`, is real and at
   least the absolute value of the integral in 1.

Here the integrals are `oesterleIntegral` and its normalisation `(2π)⁻¹ ∫_ℝ … dt` on
`s = σ + it`, `K(x)` is Mathlib's
`mellinInv σ (fun s => d^(s - 1/2) * (M^(s + 1/2) * Γ(s + 1/2)^2) * ((s - 1/2)^3)⁻¹) x`, and 2 and 3
are stated in `ComplexOrder`. For Oesterlé's `J(U*)`, `H` is `G(U*, ·)`. Oesterlé applies 3, under
his condition (C1), with `φ` the square of the reduced-forms series less the terms
`a(q)^{-s} a(q')^{-s} ζ(2s)²` with `a(q) a(q') < U` (§3.4, p. 316); this theorem does not prove that
domination.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, (3.4.1)–(3.4.2) (p. 316).
