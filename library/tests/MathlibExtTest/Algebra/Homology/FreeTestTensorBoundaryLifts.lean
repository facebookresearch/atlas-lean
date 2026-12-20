/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.TensorEightFourNonprojectiveBoundary
public import MathlibExt.Algebra.Homology.CategoricalFourTermBoundaryHomSequence
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Free test-object lifts that do not descend through modulo two

The original modulo-two target lifts after precomposition with the free integer module.
Native projectivity gives this lift and the complete exact Hom sequence. Every such
free lift fails to descend through the quotient test object, because its descended
map would contradict the explicit nonprojective boundary obstruction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits TensorEightFourNonprojectiveBoundary

namespace FreeTestTensorBoundaryLifts

/-- The free integer module is the regular projective test object. -/
abbrev P := ModuleCat.of ℤ ℤ

/-- Reduction modulo two maps the free test object onto the original test object. -/
def quotientTest : P ⟶ M₂ := ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap

/-- Every modulo-two test coordinate has its original integer representative. -/
instance quotientTest_epi : Epi quotientTest := (ModuleCat.epi_iff_surjective _).2 (by
  intro y
  refine ⟨(y.val : ℤ), ?_⟩
  fin_cases y <;> rfl)

/-- Native projectivity of the regular module makes its complete boundary Hom sequence exact. -/
theorem freeHomSequence_exact : (S_exact.boundaryHomSequence T P).Exact :=
  S_exact.boundaryHomSequence_exact T P

/-- The original target has zero cokernel obstruction after its quotient-test precomposition. -/
theorem freeTarget_obstruction_zero :
    (quotientTest ≫ targetKernel) ≫ cokernel.π boundary = 0 := by
  rw [Category.assoc, targetKernel_obstruction_zero, comp_zero]

/-- The native projective construction gives an actual free lift of the retained target. -/
def freeLift : P ⟶ cokernel (T.map u) :=
  S_exact.projectiveBoundaryLift T P (quotientTest ≫ targetKernel) freeTarget_obstruction_zero

/-- The free lift has the original target value on every integer test coordinate. -/
theorem freeLift_comp : freeLift ≫ boundary = quotientTest ≫ targetKernel :=
  S_exact.projectiveBoundaryLift_comp T P (quotientTest ≫ targetKernel) freeTarget_obstruction_zero

/-- No actual free lift of this target descends through the quotient test object. -/
theorem any_free_lift_not_descend (z : P ⟶ cokernel (T.map u))
    (hz : z ≫ boundary = quotientTest ≫ targetKernel) :
    ¬∃ s : M₂ ⟶ cokernel (T.map u), quotientTest ≫ s = z := by
  rintro ⟨s, hs⟩
  apply targetKernel_no_lift
  refine ⟨s, ?_⟩
  apply (cancel_epi quotientTest).1
  rw [← Category.assoc, hs, hz]

/-- The constructed native projective free lift is one such non-descending lift. -/
theorem freeLift_not_descend :
    ¬∃ s : M₂ ⟶ cokernel (T.map u), quotientTest ≫ s = freeLift :=
  any_free_lift_not_descend freeLift freeLift_comp

end FreeTestTensorBoundaryLifts
