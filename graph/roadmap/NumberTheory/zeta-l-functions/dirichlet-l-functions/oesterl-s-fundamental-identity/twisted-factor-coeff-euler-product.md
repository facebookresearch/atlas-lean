# The Euler product of a twisted factor series

Let `D ≠ -1`, `χ_D(n) = (D/n)` the
Kronecker symbol, and `γ : ℕ →*₀ ℂ` completely multiplicative with `|γ(n)| ≤ 1` for every `n`.
Then the coefficients `twistedFactorCoeff D γ = |μ| γ √· ⍟ χ_D γ √·`:
* are multiplicative;
* have the local power series `(1 + γ(p)√p X) ∑_k (χ_D(p) γ(p)√p)^k X^k` at every prime `p`;
* for `Re s > 3/2`, have an absolutely convergent L-series, equal to the Euler product
  `∏_p (1 + γ(p)√p p^{-s}) (1 - χ_D(p) γ(p)√p p^{-s})⁻¹`.

## Sources

- the Euler product in condition (C2) of J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3 (p. 314), for the `G = L(f ⊗ χ, s)/L(f ⊗ λ, s)` of §4.1 (p. 319).
