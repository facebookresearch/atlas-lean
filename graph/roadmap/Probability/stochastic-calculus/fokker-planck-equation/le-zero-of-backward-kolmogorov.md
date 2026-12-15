# Maximum principle on `ℝⁿ` for subsolutions bounded above with bounded drift

Let `v` be
continuous on `ℝⁿ × [t₀, T]` with `v ≤ M` there, of class `C²` in `x` and differentiable in `t`
at every time `t₀ ≤ t < T`, and let `|bᵢ(x, t)| ≤ B` for `t₀ ≤ t < T`. If
`-∂ₜv - Δv + ⟨b, ∇v⟩ ≤ 0` on `ℝⁿ × [t₀, T)`, with `Δv = div ∇v`, and `v(x, T) ≤ 0` for every `x`,
then `v ≤ 0` on `ℝⁿ × [t₀, T]`.

## Sources

- derived here, by comparing `v` at a maximum of `v - w` with the barrier `w = ε e^{λ(T - t)} (1 + ∑ᵢ xᵢ²)`, `λ = 2n + nB² + 1`.
