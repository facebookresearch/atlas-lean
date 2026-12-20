/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.IntegralSectionShear

/-!
# An actual nondiagonal integral presentation-pair transport

The identity row and the row with middle and relation components equal
to multiplication by three have the same original two-residue component.
Their common-pullback map has an actual triangular stable transport.
It reads three on the kernel coordinate and one on the projective diagonal,
with a nonzero unit off-diagonal. Reduction to the original two-residue
object detects the latter without an input comparison or nonzero premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.ShortComplex.IntegralTensorComparison
open CategoryTheory.ProjectivePresentation.IntegralTwo
open CategoryTheory.ProjectivePresentation.StableKernel.IntegralTwoShear

namespace CategoryTheory.ProjectivePresentation.StableKernel.IntegralTwoPair

local notation "P" => integerTwoPresentation

/-- The actual triple middle and relation components lift the identity two-residue map. -/
def tripleRowMap : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence P.f where
  τ₁ := (3 : ℤ) • 𝟙 (kernel P.f)
  τ₂ := (3 : ℤ) • 𝟙 P.p
  τ₃ := 𝟙 residueTwo
  comm₁₂ := by
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Category.id_comp, Category.comp_id]
  comm₂₃ := by
    simpa only [Category.comp_id] using triple_lift_comp

/-- Both actual presentation rows have the same original object component. -/
lemma tripleRow_base :
    (𝟙 (ShortComplex.kernelSequence P.f)).τ₃ = tripleRowMap.τ₃ := rfl

/-- The common-pullback map gives an actual integral stable transport with identity lifts. -/
def integralPairTransport : kernel P.f ⊞ P.p ⟶ kernel P.f ⊞ P.p :=
  chartTransport (𝟙 (ShortComplex.kernelSequence P.f)) tripleRowMap tripleRow_base
    (𝟙 P.p) identity_lift_comp (𝟙 P.p) identity_lift_comp

/-- The actual pair correction is the original integral relation chart, with unit coefficient. -/
lemma integralPair_sectionCorrection :
    sectionCorrection (𝟙 (ShortComplex.kernelSequence P.f)) tripleRowMap tripleRow_base
        (𝟙 P.p) identity_lift_comp (𝟙 P.p) identity_lift_comp = relationChart.hom := by
  apply (cancel_mono (kernel.ι P.f)).mp
  rw [sectionCorrection_inclusion, integerTwoRelationsIso_inclusion]
  simp only [tripleRowMap, ShortComplex.id_τ₂, Category.id_comp, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change 3 * x - x = (2 : ℤ) * x
  ring

/-- The actual kernel column is multiplication by three followed by the kernel inclusion. -/
@[reassoc] lemma integralPairTransport_inl :
    biprod.inl ≫ integralPairTransport = (3 : ℤ) • (biprod.inl : kernel P.f ⟶ _) := by
  rw [integralPairTransport, chartTransport_inl]
  simp only [tripleRowMap, Preadditive.zsmul_comp, Category.id_comp]

/-- The actual projective diagonal remains the identity. -/
@[reassoc] lemma integralPairTransport_inr_snd :
    biprod.inr ≫ integralPairTransport ≫ biprod.snd = 𝟙 P.p := by
  rw [integralPairTransport, chartTransport_inr_snd]
  exact ShortComplex.id_τ₂ _

/-- The actual off-diagonal term has the original relation-chart characteristic. -/
@[reassoc] lemma integralPairTransport_inr_fst :
    biprod.inr ≫ integralPairTransport ≫ biprod.fst = relationChart.hom := by
  rw [integralPairTransport, chartTransport_inr_fst, integralPair_sectionCorrection]

/-- The unit off-diagonal is read through the original integral kernel chart. -/
@[reassoc] lemma integralPairTransport_inr_integer_read :
    biprod.inr ≫ integralPairTransport ≫ biprod.fst ≫ relationChart.inv = 𝟙 rankOne := by
  rw [integralPairTransport_inr_fst_assoc, Iso.hom_inv_id]

/-- The original kernel-unit input has coefficient three in the actual output chart. -/
@[reassoc] lemma integralPairTransport_inl_integer_read :
    relationChart.hom ≫ biprod.inl ≫ integralPairTransport ≫ biprod.fst ≫
      relationChart.inv = (3 : ℤ) • 𝟙 rankOne := by
  rw [← Category.assoc biprod.inl integralPairTransport,
    integralPairTransport_inl]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc,
    biprod.inl_fst, Category.id_comp, Category.comp_id, Iso.hom_inv_id]

/-- The actual projective unit is transported to a unit relation coordinate. -/
lemma integralPairTransport_projectiveUnit_kernel :
    relationChart.inv ((biprod.fst : kernel P.f ⊞ P.p ⟶ kernel P.f)
      (integralPairTransport projectiveUnit)) = (1 : ℤ) := by
  have h := congrArg (fun f : rankOne ⟶ rankOne => f (1 : ℤ))
    integralPairTransport_inr_integer_read
  simpa only [projectiveUnit, ModuleCat.comp_apply, ModuleCat.id_apply] using h

/-- The same actual transported vector retains its original projective unit coordinate. -/
lemma integralPairTransport_projectiveUnit_projective :
    (biprod.snd : kernel P.f ⊞ P.p ⟶ P.p) (integralPairTransport projectiveUnit) = (1 : ℤ) := by
  have h := congrArg (fun f : rankOne ⟶ rankOne => f (1 : ℤ))
    integralPairTransport_inr_snd
  simpa only [projectiveUnit, ModuleCat.comp_apply, ModuleCat.id_apply] using h

/-- The actual off-diagonal is detected by the original nonzero two-residue unit. -/
lemma integralPairTransport_offDiagonal_residue_nonzero :
    residueReduction (relationChart.inv
      ((biprod.fst : kernel P.f ⊞ P.p ⟶ kernel P.f)
        (integralPairTransport projectiveUnit))) ≠ 0 := by
  rw [integralPairTransport_projectiveUnit_kernel]
  change ((1 : ℤ) : ZMod 2) ≠ 0
  norm_num

/-- The original projective-unit vector proves that this actual pair transport is nonidentity. -/
lemma integralPairTransport_ne_id : integralPairTransport ≠ 𝟙 _ := by
  intro h
  have he := congrArg (fun f : kernel P.f ⊞ P.p ⟶ kernel P.f ⊞ P.p =>
    relationChart.inv ((biprod.fst : kernel P.f ⊞ P.p ⟶ kernel P.f)
      (f projectiveUnit))) h
  simp only [integralPairTransport_projectiveUnit_kernel, ModuleCat.id_apply,
    projectiveUnit_kernel_zero] at he
  norm_num at he

end CategoryTheory.ProjectivePresentation.StableKernel.IntegralTwoPair
