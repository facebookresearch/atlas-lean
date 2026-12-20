/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.SectionShear
public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.IntegralTwoDefect
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# A nonidentity integral shear over the two-residue quotient

The actual integral presentation of the two-residue module admits both
the identity and multiplication by three as lifts of the same original
quotient map. Their difference is multiplication by minus two. The
constructed stable chart transition reads a minus-one relation coordinate
on its projective unit vector, while keeping its projective coordinate
equal to one. This proves that the shear is not the identity without
assuming a nonzero class or an expected comparison isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.ShortComplex.IntegralTensorComparison
open CategoryTheory.ProjectivePresentation.IntegralTwo

namespace CategoryTheory.ProjectivePresentation.StableKernel.IntegralTwoShear

local notation "P" => integerTwoPresentation

/-- The identity is an actual lift of the original integer reduction presentation. -/
lemma identity_lift_comp : (𝟙 P.p) ≫ P.f = P.f := Category.id_comp _

/-- Multiplication by three is another actual lift of the same two-residue quotient. -/
lemma triple_lift_comp : ((3 : ℤ) • 𝟙 P.p) ≫ P.f = P.f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((3 * x : ℤ) : ZMod 2) = (x : ZMod 2)
  rw [Int.cast_mul]
  norm_num

/-- The actual relation coordinate is identified with the original rank-one integer object. -/
abbrev relationChart : rankOne ≅ kernel P.f := integerTwoRelationsIso

/-- The two actual lifts construct the integral stable chart transition. -/
def integralShear : kernel P.f ⊞ P.p ≅ kernel P.f ⊞ P.p :=
  sectionChangeIso P P (𝟙 P.p) identity_lift_comp
    ((3 : ℤ) • 𝟙 P.p) triple_lift_comp

/-- The native section difference is the negative original integral relation coordinate. -/
lemma integralSectionDifference :
    sectionDifference P P (𝟙 P.p) identity_lift_comp
        ((3 : ℤ) • 𝟙 P.p) triple_lift_comp = (-1 : ℤ) • relationChart.hom := by
  apply (cancel_mono (kernel.ι P.f)).mp
  rw [sectionDifference_inclusion, Preadditive.zsmul_comp, integerTwoRelationsIso_inclusion]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x - 3 * x = (-1 : ℤ) * (2 * x)
  ring

/-- The actual kernel component reads minus identity after the native integral relation chart. -/
@[reassoc] lemma integralShear_inr_kernel_read :
    biprod.inr ≫ integralShear.hom ≫ biprod.fst ≫ relationChart.inv =
      (-1 : ℤ) • 𝟙 rankOne := by
  rw [integralShear, sectionChangeIso_inr_fst_assoc,
    integralSectionDifference, Preadditive.zsmul_comp, Iso.hom_inv_id]

/-- The actual projective component of the shear is the original identity. -/
@[reassoc] lemma integralShear_inr_projective_read :
    biprod.inr ≫ integralShear.hom ≫ biprod.snd = 𝟙 P.p :=
  sectionChangeIso_inr_snd P P (𝟙 P.p) identity_lift_comp
    ((3 : ℤ) • 𝟙 P.p) triple_lift_comp

/-- The original projective unit gives an actual vector in the native stable object. -/
def projectiveUnit : kernel P.f ⊞ P.p :=
  (biprod.inr : P.p ⟶ kernel P.f ⊞ P.p) (1 : ℤ)

/-- The constructed transition reads minus one on the actual unit relation coordinate. -/
lemma integralShear_projectiveUnit_kernel :
    relationChart.inv ((biprod.fst : kernel P.f ⊞ P.p ⟶ kernel P.f)
      (integralShear.hom projectiveUnit)) = (-1 : ℤ) := by
  have h := congrArg (fun f : rankOne ⟶ rankOne => f (1 : ℤ))
    integralShear_inr_kernel_read
  simpa only [projectiveUnit, ModuleCat.comp_apply] using h

/-- The same actual vector keeps its original projective coordinate equal to one. -/
lemma integralShear_projectiveUnit_projective :
    (biprod.snd : kernel P.f ⊞ P.p ⟶ P.p) (integralShear.hom projectiveUnit) = (1 : ℤ) := by
  have h := congrArg (fun f : rankOne ⟶ rankOne => f (1 : ℤ))
    integralShear_inr_projective_read
  simpa only [projectiveUnit, ModuleCat.comp_apply, ModuleCat.id_apply] using h

/-- The original unit vector has zero relation coordinate before changing the section. -/
lemma projectiveUnit_kernel_zero :
    relationChart.inv ((biprod.fst : kernel P.f ⊞ P.p ⟶ kernel P.f) projectiveUnit) = 0 := by
  have h := congrArg (fun f : rankOne ⟶ kernel P.f => f (1 : ℤ))
    (biprod.inr_fst : (biprod.inr : P.p ⟶ kernel P.f ⊞ P.p) ≫ biprod.fst = 0)
  simpa only [projectiveUnit, ModuleCat.comp_apply, ModuleCat.zero_apply, map_zero] using
    congrArg relationChart.inv h

/-- The actual integral chart transition is nonidentity over the same torsion quotient. -/
lemma integralShear_hom_ne_id : integralShear.hom ≠ 𝟙 _ := by
  intro h
  have he := congrArg (fun f : kernel P.f ⊞ P.p ⟶ kernel P.f ⊞ P.p =>
    relationChart.inv ((biprod.fst : kernel P.f ⊞ P.p ⟶ kernel P.f)
      (f projectiveUnit))) h
  simp only [integralShear_projectiveUnit_kernel, ModuleCat.id_apply,
    projectiveUnit_kernel_zero] at he
  norm_num at he

/-- Actual reduction detects a nonzero residue of the constructed minus-one coordinate. -/
lemma integralShear_unit_residue_nonzero :
    (residueReduction : rankOne ⟶ residueTwo)
      (relationChart.inv ((biprod.fst : kernel P.f ⊞ P.p ⟶ kernel P.f)
        (integralShear.hom projectiveUnit))) ≠ 0 := by
  rw [integralShear_projectiveUnit_kernel]
  change ((-1 : ℤ) : ZMod 2) ≠ 0
  norm_num

end CategoryTheory.ProjectivePresentation.StableKernel.IntegralTwoShear
