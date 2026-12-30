# Exists path composition₂ above of fibration

Let `p : X ⟶ Y` in `SSet.{u}` have the right lifting property against the horn inclusion
`(horn 2 2).ι`; for example, `p` is a simplicial fibration. Suppose `x₀₂, x₁₂ : Δ[1] ⟶ X` have
the same terminal vertex, `δ 0 ≫ x₀₂ = δ 0 ≫ x₁₂`, and lie above the faces `δ 1 ≫ s` and `δ 0
≫ s` of `s : Δ[2] ⟶ Y`. There is `x₀₁ : Δ[1] ⟶ X` with `δ 1 ≫ x₀₁ = δ 1 ≫ x₀₂`, `δ 0 ≫ x₀₁ = δ
1 ≫ x₁₂`, and `x₀₁ ≫ p = δ 2 ≫ s`. Here `δ` denotes `stdSimplex.δ`.
