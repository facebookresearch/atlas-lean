/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SnakeCoefficientImage

/-!
# Coefficient comparison for the native snake connecting morphism

For split rows and an arbitrary additive coefficient functor, the image
of the connecting morphism factors through the native connecting map of
the coefficient-image diagram. The endpoint maps are the raw kernel and
cokernel comparisons. They are not required to be isomorphisms.

The proof lifts the same third-column kernel point through the two row
splittings and uses the native characterization of both connecting maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.SnakeInput

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : SnakeInput C) (F : C ⥤ D) [F.Additive]

/-- Additive coefficients carry the connecting morphism through the raw endpoint comparisons.

\(F(\delta)=\kappa_3\star\delta_F\star\zeta_1\).

Source: derived here. -/
theorem map_δ_coefficientImage (s : S.L₁.Splitting) (t : S.L₂.Splitting) :
    F.map S.δ = (coefficientKernelComparison S F).τ₃ ≫
      (coefficientImage S F s t).δ ≫ (coefficientCokernelComparison S F).τ₁ := by
  let x₂ := S.v₀₁.τ₃ ≫ s.s
  have h₂ : x₂ ≫ S.L₁.g = S.v₀₁.τ₃ := by
    dsimp [x₂]
    rw [Category.assoc, s.s_g, Category.comp_id]
  have hz : (x₂ ≫ S.v₁₂.τ₂) ≫ S.L₂.g = 0 := by
    rw [Category.assoc, S.v₁₂.comm₂₃, ← Category.assoc, h₂, S.w₀₂_τ₃]
  let x₁ := (x₂ ≫ S.v₁₂.τ₂) ≫ t.r
  have h₁ : x₁ ≫ S.L₂.f = x₂ ≫ S.v₁₂.τ₂ := by
    dsimp [x₁]
    rw [Category.assoc, t.r_f, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, hz, zero_comp, sub_zero]
  have hδ : S.δ = x₁ ≫ S.v₂₃.τ₁ := by
    simpa only [Category.id_comp] using S.δ_eq (𝟙 S.L₀.X₃) x₂ x₁
      (by simpa only [Category.id_comp] using h₂) h₁
  have h₂F : F.map x₂ ≫ (coefficientImage S F s t).L₁.g =
      (coefficientKernelComparison S F).τ₃ ≫ (coefficientImage S F s t).v₀₁.τ₃ := by
    rw [coefficientKernelComparison_head]
    change F.map x₂ ≫ F.map S.L₁.g = F.map S.v₀₁.τ₃
    rw [← F.map_comp, h₂]
  have h₁F : F.map x₁ ≫ (coefficientImage S F s t).L₂.f =
      F.map x₂ ≫ (coefficientImage S F s t).v₁₂.τ₂ := by
    change F.map x₁ ≫ F.map S.L₂.f = F.map x₂ ≫ F.map S.v₁₂.τ₂
    rw [← F.map_comp, h₁, F.map_comp]
  have h := (coefficientImage S F s t).δ_eq (coefficientKernelComparison S F).τ₃
    (F.map x₂) (F.map x₁) h₂F h₁F
  have hζ := congrArg (fun q => q ≫ (coefficientCokernelComparison S F).τ₁) h
  simp only [Category.assoc] at hζ
  rw [coefficientCokernelComparison_tail] at hζ
  rw [hδ, F.map_comp]
  exact hζ.symm

/-- An epic kernel comparison and monic cokernel comparison reflect zero of the image boundary.

\(\operatorname{Epi}(\kappa_3),\ \operatorname{Mono}(\zeta_1)
\ \Longrightarrow\ F(\delta)=0\iff\delta_F=0\).

Source: derived here. -/
theorem map_δ_eq_zero_iff_coefficientImage (s : S.L₁.Splitting) (t : S.L₂.Splitting)
    [Epi (coefficientKernelComparison S F).τ₃]
    [Mono (coefficientCokernelComparison S F).τ₁] :
    F.map S.δ = 0 ↔ (coefficientImage S F s t).δ = 0 := by
  rw [map_δ_coefficientImage]
  constructor
  · intro h
    have hz : ((coefficientKernelComparison S F).τ₃ ≫
        (coefficientImage S F s t).δ) ≫ (coefficientCokernelComparison S F).τ₁ =
        0 ≫ (coefficientCokernelComparison S F).τ₁ := by
      simpa only [Category.assoc, zero_comp] using h
    have hk := (cancel_mono (coefficientCokernelComparison S F).τ₁).mp hz
    exact (cancel_epi (coefficientKernelComparison S F).τ₃).mp
      (hk.trans comp_zero.symm)
  · intro h
    rw [h, zero_comp, comp_zero]

end CategoryTheory.ShortComplex.SnakeInput

