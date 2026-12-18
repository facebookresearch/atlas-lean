/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.LinearCoefficients
public import MathlibExtTest.Algebra.Category.CommAlgCat.SquareZeroCoefficientPushoutValues

/-!
# Scalar values on nonsplit finite extension classes

The canonical coefficient scalar action sends twice the class of ℤ/9 → ℤ/3
to its distinct inverse. The scalar three is zero in the base algebra and
therefore annihilates this nonzero class. The actual linear coefficient map
for multiplication by two sends its scalar double back to the original class.

The retained ℤ/4 → ℤ/2 class is nonzero, has zero group double, and is killed
by the scalar two in its base algebra. All values use the published extension
classes and the existing coefficient-pushout comparisons.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CommAlgCat

namespace MathlibExtTest.FramedSquareZeroScalarValues

private abbrev S : CommAlgCat ℤ := CommAlgCat.of ℤ (ZMod 3)
private abbrev M : ModuleCat (ZMod 3) := ModuleCat.of (ZMod 3) (ZMod 3)

private noncomputable instance : Module ↥S (Exalcomm S M) :=
  CommAlgCat.instModuleExalcomm S M

/-- The extension class underlying the nonsplit inverse witness. -/
private def classOfPublishedWitness {c : Exalcomm S M}
    (_ : -c ≠ c) : Exalcomm S M := c

private abbrev c : Exalcomm S M :=
  classOfPublishedWitness SquareZeroZModNineBaerInverse.baer_inverse_ne_self

private abbrev doubleCoefficient : M.carrier →ₗ[↥S] M.carrier :=
  (2 : ↥S) • LinearMap.id

/-- The published natural-cast obstruction at three detects the nonzero class. -/
private theorem class_nonzero : c ≠ 0 := SquareZeroZModNineBaerInverse.nonsplitClass_ne_zero

/-- The canonical scalar double is its distinct negative, through actual coefficient pushout. -/
private theorem scalar_two_value : (2 : ↥S) • c = -c ∧ (2 : ↥S) • c ≠ c := by
  change exalcommPushout doubleCoefficient c = -c ∧
    exalcommPushout doubleCoefficient c ≠ c
  exact SquareZeroCoefficientPushoutValues.Nine.double_class_distinct

/-- Three annihilates the class because it is the zero scalar in the base algebra. -/
private theorem scalar_three_zero : (3 : ↥S) • c = 0 := by
  rw [show (3 : ↥S) = 0 by decide, zero_smul]

/-- The actual S-linear coefficient map sends the scalar double to the original nonzero class. -/
private theorem linear_double_on_scalar_two :
    exalcommPushoutLinearMap doubleCoefficient ((2 : ↥S) • c) = c ∧
      exalcommPushoutLinearMap doubleCoefficient ((2 : ↥S) • c) ≠ 0 := by
  let f := exalcommPushoutLinearMap doubleCoefficient
  have hf : f c = -c := by
    change exalcommPushoutLinearMap doubleCoefficient c = -c
    rw [exalcommPushoutLinearMap_apply]
    exact SquareZeroCoefficientPushoutValues.Nine.double_class_distinct.1
  have h : f ((2 : ↥S) • c) = c := by
    calc
      f ((2 : ↥S) • c) = (2 : ↥S) • f c := f.map_smul (2 : ↥S) c
      _ = (2 : ↥S) • (-c) := congrArg (fun x : Exalcomm S M => (2 : ↥S) • x) hf
      _ = c := by
        rw [show (2 : ↥S) = (-1 : ↥S) by decide, neg_one_smul, neg_neg]
  exact ⟨h, fun hz => class_nonzero (h.symm.trans hz)⟩

private abbrev S₂ := SquareZeroZModFour.S
private abbrev c₂ := SquareZeroZModFourBaerGroup.nonsplitClass

private noncomputable instance : Module ↥S₂ (Exalcomm S₂ SquareZeroZModFour.M) :=
  CommAlgCat.instModuleExalcomm S₂ SquareZeroZModFour.M

/-- The retained nonzero ZMod4 class has both zero group double and zero base-scalar double. -/
private theorem four_nonzero_double_values : c₂ ≠ 0 ∧ c₂ + c₂ = 0 ∧ (2 : ↥S₂) • c₂ = 0 := by
  refine ⟨SquareZeroZModFourBaerGroup.nonsplitClass_ne_zero,
    SquareZeroZModFourBaerGroup.nonsplitClass_add_self, ?_⟩
  rw [show (2 : ↥S₂) = 0 by decide, zero_smul]

end MathlibExtTest.FramedSquareZeroScalarValues
