# Exists path composition above of fibration

Let `p : X ⟶ Y` in `SSet.{u}` have the right lifting property against the inner horn inclusion
`(horn 2 1).ι`; for example, `p` is a simplicial fibration. Suppose edges `x₀₁, x₁₂ : Δ[1] ⟶ X`
satisfy `δ 0 ≫ x₀₁ = δ 1 ≫ x₁₂`, and `s : Δ[2] ⟶ Y` satisfies `δ 2 ≫ s = x₀₁ ≫ p` and `δ 0 ≫ s
= x₁₂ ≫ p`, where `δ` denotes `stdSimplex.δ`. There is `x₀₂ : Δ[1] ⟶ X` with `δ 1 ≫ x₀₂ = δ 1
≫ x₀₁`, `δ 0 ≫ x₀₂ = δ 0 ≫ x₁₂`, and `x₀₂ ≫ p = δ 1 ≫ s`.
