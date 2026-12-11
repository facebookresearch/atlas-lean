# The Rankin–Epstein integrand is bounded

Let `N ≥ 1`, let `f, g` be cusp forms of weight `k`
on `Γ₁(N)` such that `|f ḡ yᵏ|` is invariant under `Γ₀(N)` (for example cusp forms on `Γ₀(N)`,
`exists_norm_mul_binaryThetaΛ₀_le`; cusp forms of type `(k, ε)` for a common Dirichlet
character `ε` of `f` and `g` are another example, not treated here), and let `d ∣ N`. For `w` in
the upper half-plane let `Q_w(m, n) = |m + nw|² / Im w`, and let `Λ₀(w, s)` (`binaryThetaΛ₀`) be
the entire part `Λ(w, s) + 1/s + 1/(1 - s)` of the completed Epstein zeta function `Λ(w, s)` of
`Q_w`: the Mellin transform of `Θ_w(t) - 1` on `t > 1` and of `Θ_w(t) - t^{-1}` on `0 < t < 1`,
where `Θ_w(t) = ∑_{(m, n) ∈ ℤ²} e^{-π t Q_w(m, n)}`. For real `σ₀, σ₁` there is a constant `K` with

$$\left| f(z)\, \overline{g(z)}\, (\operatorname{Im} z)^k\, \Lambda_0(Nz/d, s) \right| \le K$$

for every `z` in the upper half-plane and every `s` with `σ₀ ≤ Re s ≤ σ₁`.

Pick `σ ∈ SL₂(ℤ)` with `τ = σ z` in the standard fundamental domain `𝒟`. The product `f ḡ yᵏ` at `z`
equals, in absolute value, its value at `q⁻¹ τ` for the representative `q` of the coset of `σ` in
`SL₂(ℤ)/Γ₀(N)`; at each of these finitely many cusps it decays like `e^{-2π Im τ / N}`
(`CuspForm.exists_bound_petersson_smul`), and it is bounded everywhere
(`CuspFormClass.petersson_bounded_left`). By the `SL₂(ℤ)`-invariance of `Λ₀(·, s)`
(`binaryThetaFEPair_Λ₀_smul`), `Λ₀(Nz/d, s) = Λ₀(γ (Nz/d), s)` with `γ (Nz/d) ∈ 𝒟`, and
`√3/2 ≤ Im γ (Nz/d) ≤ (N/d) Im τ` (`im_smul_le_of_mem_fd`, from `|uτ + v| ≥ 1` on `𝒟`), so the
uniform bound for `Λ₀` (`exists_norm_binaryThetaFEPair_Λ₀_le`) gives
`|Λ₀(Nz/d, s)| ≤ C ((N/d) Im τ)^A`. The exponential decay beats this polynomial growth.

## Sources

- worked out from the bounds above.
