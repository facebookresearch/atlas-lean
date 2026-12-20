/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PresentationRightExactCoefficientLifts
public import MathlibExtTest.Algebra.Homology.RankTwoPresentationTensorControl
public import MathlibExtTest.Algebra.Homology.IntegerFourPresentationTensorLoss
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Right-exact lifting survives loss of the presentation inclusion

Tensoring the two integer presentations with `ZMod 2` destroys monicity of
their first maps. It nevertheless retains exactness and an epic quotient by
its native adjunction. The mapped nonzero identity obstruction is zero, so
the weaker right-exact criterion constructs a quotient lift. This separates
the actual lifting result from the failed short-exact presentation condition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatRightExactPresentation

open CategoryTheory Limits ShortComplex
open MathlibExtTest.IntegerFourPresentation MathlibExtTest.RankTwoPresentation

local notation "T₂" =>
  CategoryTheory.MonoidalCategory.tensorRight (ModuleCat.of ℤ (ZMod 2))

/-- The native closed-category adjunction supplies all finite-colimit preservation. -/
instance tensorTwo_preservesFiniteColimits : PreservesFiniteColimits T₂ := by infer_instance

/-- The rank-two mapped presentation is right exact despite its nonmonic first map. -/
theorem pairTensor_rightExact_not_shortExact :
    (pairPresentation.map T₂).Exact ∧ Epi (pairPresentation.map T₂).g ∧
      ¬ (pairPresentation.map T₂).ShortExact :=
  ⟨pairPresentation.rightExactCoefficientPresentation_exact T₂ pairPresentation_shortExact,
    pairPresentation.rightExactCoefficientPresentation_epi T₂ pairPresentation_shortExact,
    pairPresentation_tensor_not_shortExact⟩

/-- The weaker right-exact criterion earns a quotient lift of the original mapped identity. -/
theorem exists_tensor_identity_lift :
    ∃ q : T₂.obj (ModuleCat.of ℤ (ZMod 4)) ⟶ T₂.obj (ModuleCat.of ℤ (ZMod 8)),
      q ≫ T₂.map eightToFour = T₂.map (𝟙 (ModuleCat.of ℤ (ZMod 4))) := by
  apply (fourPresentation.rightExactCoefficientObstruction_lift_iff eightToFour T₂
    fourPresentation_shortExact (𝟙 _) eightStage eightStage_comp).1
  exact eightStage_tensor_obstruction_zero

/-- The original rank-two stage lift reads only the first integer coordinate. -/
def pairEightStage : integerPair ⟶ ModuleCat.of ℤ (ZMod 8) :=
  ModuleCat.ofHom (eightStage.hom.comp (LinearMap.fst ℤ ℤ ℤ))

/-- The rank-two stage lift retains its original reduction composite. -/
theorem pairEightStage_comp : pairEightStage ≫ eightToFour = pairPresentation.g ≫ 𝟙 _ := by
  apply ModuleCat.hom_ext
  ext x
  have h := congrArg (fun f => f x.1) eightStage_comp
  exact h

/-- The strict first-coordinate embedding retains the original rank-one stage lift. -/
theorem pairEightStage_restrict : intoPairPresentation.τ₂ ≫ pairEightStage = eightStage := by
  apply ModuleCat.hom_ext
  ext x
  rfl

/-- The rank-two original identity obstruction is nonzero before coefficient transport. -/
theorem pairEightStage_obstruction_nonzero :
    pairPresentation.presentationObstructionClass eightToFour (𝟙 _) pairEightStage
      pairEightStage_comp ≠ 0 := by
  intro h
  have hp := congrArg (presentationObstructionPullback eightToFour intoPairPresentation) h
  rw [presentationObstructionPullback_class, map_zero] at hp
  have hs := pairEightStage_restrict
  have hp' : fourPresentation.presentationObstructionClass eightToFour (𝟙 _) eightStage
      eightStage_comp = 0 := by
    simpa only [hs, intoPairPresentation, Category.id_comp] using hp
  exact eightStage_obstruction_nonzero hp'

/-- The rank-two stage restriction factors through the original integer multiplier four. -/
theorem pairEightStage_first_comp :
    pairPresentation.f ≫ pairEightStage =
      ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ) ≫ fourInclusion ≫ eightStage := by
  apply ModuleCat.hom_ext
  ext x
  rfl

/-- Coefficients kill the complete rank-two stage restriction. -/
theorem pairEightStage_tensor_first_zero :
    T₂.map pairPresentation.f ≫ T₂.map pairEightStage = 0 := by
  rw [← T₂.map_comp, pairEightStage_first_comp, T₂.map_comp, T₂.map_comp,
    fourInclusion_tensor_zero, zero_comp, comp_zero]

/-- The mapped rank-two identity obstruction is zero without a monic mapped inclusion. -/
theorem pairEightStage_tensor_obstruction_zero :
    (pairPresentation.map T₂).presentationObstructionClass (T₂.map eightToFour)
      (T₂.map (𝟙 (ModuleCat.of ℤ (ZMod 4)))) (T₂.map pairEightStage)
      (by rw [← T₂.map_comp, pairEightStage_comp, T₂.map_comp]) = 0 := by
  have hk : (pairPresentation.map T₂).presentationKernelRestriction (T₂.map eightToFour)
      (T₂.map (𝟙 (ModuleCat.of ℤ (ZMod 4)))) (T₂.map pairEightStage)
      (by rw [← T₂.map_comp, pairEightStage_comp, T₂.map_comp]) = 0 := by
    apply (cancel_mono (kernel.ι (T₂.map eightToFour))).1
    rw [(pairPresentation.map T₂).presentationKernelRestriction_ι, zero_comp]
    exact pairEightStage_tensor_first_zero
  rw [presentationObstructionClass, hk, map_zero]

/-- The right-exact image constructs a quotient lift from the same original rank-two class. -/
theorem pairTensor_identity_lift :
    ∃ q : T₂.obj pairPresentation.X₃ ⟶ T₂.obj (ModuleCat.of ℤ (ZMod 8)),
      q ≫ T₂.map eightToFour = T₂.map (𝟙 (ModuleCat.of ℤ (ZMod 4))) := by
  apply (pairPresentation.rightExactCoefficientObstruction_lift_iff eightToFour T₂
    pairPresentation_shortExact (𝟙 _) pairEightStage pairEightStage_comp).1
  exact pairEightStage_tensor_obstruction_zero

/-- Nonzero original obstruction and actual coefficient lifting coexist with lost short
exactness. -/
theorem nonflat_rightExact_lifting_control :
    pairPresentation.presentationObstructionClass eightToFour (𝟙 _) pairEightStage
        pairEightStage_comp ≠ 0 ∧
      (pairPresentation.map T₂).Exact ∧ ¬ (pairPresentation.map T₂).ShortExact ∧
      ∃ q : T₂.obj pairPresentation.X₃ ⟶ T₂.obj (ModuleCat.of ℤ (ZMod 8)),
        q ≫ T₂.map eightToFour = T₂.map (𝟙 (ModuleCat.of ℤ (ZMod 4))) :=
  ⟨pairEightStage_obstruction_nonzero, pairTensor_rightExact_not_shortExact.1,
    pairPresentation_tensor_not_shortExact, pairTensor_identity_lift⟩

end MathlibExtTest.NonflatRightExactPresentation
