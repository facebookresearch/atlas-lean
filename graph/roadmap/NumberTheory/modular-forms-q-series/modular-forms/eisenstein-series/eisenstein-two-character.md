# The weight-two Eisenstein series with characters `E₂^{ψ,φ,t}`

Let `N ≥ 1`, let `χ` be a
Dirichlet character modulo `N`, and let `T = (ψ, φ, t)` be a triple of `CharacterTriple N χ`,
with `ψ` primitive modulo `u`, `φ` primitive modulo `v` and `t u v ∣ N`. This is the modular form
of weight two for `Γ₁(N)` whose value at `τ` is `(2 u² g(φ⁻¹))⁻¹ ∑_{w ≠ 0} W(w) ℘_w(t τ)`. The
sum runs over the nonzero `w = (w₀, w₁) ∈ (ℤ / u v ℤ)²` (it is empty when `u = v = 1`),
`℘_w = WLight.weierstrassTorsion (u * v) w`, `t τ` is `heckeDiagMatrix t • τ`,
`g(φ⁻¹) = gaussSum φ⁻¹ ZMod.stdAddChar`, and `W(w) = ψ(w₀ / v) φ⁻¹(w₁ mod v)` if `v ∣ w₀`, the
quotient `w₀ / v` being read modulo `u`, and `W(w) = 0` otherwise.
