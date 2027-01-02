# Exists path composition₀ above of fibration'

Let `p : X ⟶ Y` in `SSet.{u}` have the right lifting property against `(horn 2 0).ι`; for
example, `p` is a simplicial fibration. Let `x₀₁, x₀₂ : Δ[1] ⟶ X` satisfy `δ 1
≫ x₀₁ = δ 1 ≫ x₀₂` and `x₀₁ ≫ p = x₀₂ ≫ p`. There are an edge `x₁₂ : Δ[1] ⟶ X` and `b : Y
_⦋0⦌` such that `δ 1 ≫ x₁₂ = δ 0 ≫ x₀₁`, `δ 0 ≫ x₁₂ = δ 0 ≫ x₀₂`, and `x₁₂ ≫ p = const b`.
Here `δ` denotes `stdSimplex.δ`. No base triangle is given: the proof chooses the degenerate
`2`-simplex `stdSimplex.σ 1 ≫ x₀₁ ≫ p` of `Y`.
