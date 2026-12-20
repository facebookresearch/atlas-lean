/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarAnnihilatorBezout
public import MathlibExtTest.Algebra.Homology.ScalarModFourNonsplitLayer

/-!
# Earned coefficient inverses on the nonsplit Mod4 layer

The finite middle module is annihilated by four. The actual Bezout equation
3*3-2*4=1 therefore gives an inverse to its coefficient three. This coefficient
preserves the nonsplit short exact row with identity endpoint maps. Coefficient
two instead kills a nonzero middle vector and is not invertible.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.ScalarModFourBezoutCoefficient

open ScalarModFourNonsplitLayer

lemma modFour_annihilator : (4 : ℤ) • 𝟙 M₄ = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  fin_cases x <;> norm_num

/-- The original annihilator and arithmetic identity construct the actual inverse. -/
def tripleMiddleIso : M₄ ≅ M₄ :=
  scalarAnnihilatorBezoutIso M₄ 4 3 3 (-2) modFour_annihilator (by norm_num)

abbrev tripleMiddle : M₄ ⟶ M₄ := (3 : ℤ) • 𝟙 M₄

instance tripleMiddle_isIso : IsIso tripleMiddle := tripleMiddleIso.isIso_hom

lemma tripleMiddle_unit : tripleMiddle (1 : ZMod 4) = (3 : ZMod 4) := by norm_num

lemma tripleMiddleInverse_unit : tripleMiddleIso.inv (1 : ZMod 4) = (3 : ZMod 4) := by
  norm_num [tripleMiddleIso, scalarAnnihilatorBezoutIso]

lemma inclusion_tripleMiddle : inclusion ≫ tripleMiddle = inclusion := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  fin_cases x <;> norm_num [inclusion, inclusionAdd]

lemma tripleMiddle_projection : tripleMiddle ≫ projection = projection := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  fin_cases x <;> norm_num [projection, projectionAdd]

/-- The earned middle coefficient acts on the whole nonsplit row with identity endpoints. -/
def tripleLayerCoefficient : layerRow ⟶ layerRow where
  τ₁ := 𝟙 M₂
  τ₂ := tripleMiddle
  τ₃ := 𝟙 M₂
  comm₁₂ := (Category.id_comp _).trans inclusion_tripleMiddle.symm
  comm₂₃ := tripleMiddle_projection.trans ((Category.comp_id _).symm)

/-- The actual arithmetic inverse gives an isomorphism of the original nonsplit short complex. -/
def tripleLayerIso : layerRow ≅ layerRow :=
  ShortComplex.isoMk (Iso.refl M₂) tripleMiddleIso (Iso.refl M₂)
    (by rw [Category.id_comp];exact inclusion_tripleMiddle.symm)
    (by rw [Category.comp_id];exact tripleMiddle_projection)

lemma tripleLayerIso_hom : tripleLayerIso.hom = tripleLayerCoefficient := by
  apply ShortComplex.Hom.ext <;> rfl

/-- The coefficient-two middle operator kills a nonzero finite vector. -/
lemma doubleMiddle_two_zero : doubleMiddle (2 : ZMod 4) = 0 := by norm_num

/-- Coefficient two is not invertible on the actual middle module. -/
theorem doubleMiddle_not_isIso : ¬ IsIso doubleMiddle := by
  intro h
  letI := h
  have hinj := (ModuleCat.mono_iff_injective doubleMiddle).1 inferInstance
  have he : doubleMiddle (2 : ZMod 4) = doubleMiddle 0 := by
    rw [doubleMiddle_two_zero, map_zero]
  exact (by decide : (2 : ZMod 4) ≠ 0) (hinj he)

/-- The two actual coefficients distinguish middle inversion from middle loss. -/
theorem coefficient_inverse_and_loss :
    IsIso tripleMiddle ∧ tripleMiddle (1 : ZMod 4) = 3 ∧
      doubleMiddle (2 : ZMod 4) = 0 ∧ ¬ IsIso doubleMiddle :=
  ⟨inferInstance, tripleMiddle_unit, doubleMiddle_two_zero, doubleMiddle_not_isIso⟩

end MathlibExtTest.ScalarModFourBezoutCoefficient
