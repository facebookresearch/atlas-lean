# Exists path composition₀ above of fibration

Let `p : X ⟶ Y` in `SSet.{u}` have the right lifting property against the horn inclusion
`(horn 2 0).ι`; for example, `p` is a simplicial fibration. Suppose `x₀₁, x₀₂ : Δ[1] ⟶ X` have
the same initial vertex, `δ 1 ≫ x₀₁ = δ 1 ≫ x₀₂`, and lie above the faces `δ 2 ≫ s` and `δ 1 ≫
s` of `s : Δ[2] ⟶ Y`. There is `x₁₂ : Δ[1] ⟶ X` with `δ 1 ≫ x₁₂ = δ 0 ≫ x₀₁`, `δ 0 ≫ x₁₂ = δ 0
≫ x₀₂`, and `x₁₂ ≫ p = δ 0 ≫ s`. Here `δ` denotes `stdSimplex.δ`.
