import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma

/-!
# Native connecting mono and epi consequences from the actual middle map

In an abelian category, a native snake input retains its actual kernel and cokernel
rows. If the middle vertical component is monic, its chosen kernel component
vanishes and native connecting exactness earns monicity of the connecting map.
The epic case is dual and earns connecting epimorphism.

Source: actual native kernel/cokernel equations, their inclusion/projection
cancellation and exactness of the two native connecting pieces.
-/

noncomputable section

namespace CategoryTheory.ShortComplex.SnakeInput

open CategoryTheory CategoryTheory.Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C] (S : SnakeInput C)

/-- A monic actual middle vertical map gives a monic native connecting map.
Source: the actual chosen middle-kernel zero equation and native connecting exactness,
without an assumed connecting isomorphism or exact coefficient functor. -/
theorem mono_δ_of_middle_mono [Mono S.v₁₂.τ₂] : Mono S.δ := by
  have hk : S.v₀₁.τ₂ = 0 := (cancel_mono S.v₁₂.τ₂).1 (by
    rw [S.w₀₂_τ₂, zero_comp])
  have hg : S.L₀.g = 0 := (cancel_mono S.v₀₁.τ₃).1 (by
    simp only [← S.v₀₁.comm₂₃, hk, zero_comp])
  exact (S.L₁'.exact_iff_mono hg).1 S.L₁'_exact

/-- An epic actual middle vertical map gives an epic native connecting map.
Source: the actual chosen middle-cokernel zero equation and native connecting exactness,
without any assumed connecting outcome or coefficient flatness. -/
theorem epi_δ_of_middle_epi [Epi S.v₁₂.τ₂] : Epi S.δ := by
  have hc : S.v₂₃.τ₂ = 0 := (cancel_epi S.v₁₂.τ₂).1 (by
    rw [S.w₁₃_τ₂, comp_zero])
  have hf : S.L₃.f = 0 := (cancel_epi S.v₂₃.τ₁).1 (by
    simp only [S.v₂₃.comm₁₂, hc, comp_zero])
  exact (S.L₂'.exact_iff_epi hf).1 S.L₂'_exact

end CategoryTheory.ShortComplex.SnakeInput
