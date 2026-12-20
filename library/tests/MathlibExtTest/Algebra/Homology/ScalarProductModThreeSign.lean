/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarProductDefectSequence
public import MathlibExtTest.Algebra.Homology.MorphismSnakeIntegerThirdSign

/-!
# A modulo-three detector for the native scalar-product sign

For the scalar pair (3,0) on the integers, the native product connecting map
sends the zero-kernel unit to the negative unit cokernel class. Its actual
modulo-three detector is two, distinct from the positive ordinary-row boundary
readout one. Both source kernel points and their nonzero classes are explicit.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.ScalarProductModThreeSign

open MathlibExtTest.MorphismSnakeIntegerBoundary
open MathlibExtTest.MorphismSnakeIntegerThirdSign

abbrev zeroScalar : integerModule ⟶ integerModule := (0 : ℤ) • 𝟙 integerModule

/-- The unit identity factors through the actual kernel of the zero scalar map. -/
def productZeroKernelLift : integerModule ⟶ kernel zeroScalar :=
  kernel.lift zeroScalar (𝟙 integerModule) (by simp)

def productZeroKernelUnit : kernel zeroScalar := productZeroKernelLift (1 : ℤ)

/-- Inclusion of the chosen actual zero-kernel point is the original integer unit. -/
theorem productZeroKernelUnit_ι : kernel.ι zeroScalar productZeroKernelUnit = (1 : ℤ) := by
  have h := congrArg (fun a : integerModule ⟶ integerModule => a (1 : ℤ))
    (kernel.lift_ι zeroScalar (𝟙 integerModule) (by simp))
  simpa only [productZeroKernelUnit, productZeroKernelLift, ModuleCat.id_apply] using h

abbrev productBoundary : kernel zeroScalar ⟶ cokernel integerTriple :=
  scalarProductConnecting integerModule 3 0

/-- The native scalar-product connecting point has its actual negative unit class. -/
theorem productBoundary_unit :
    productBoundary productZeroKernelUnit = -(tripleProjection (1 : ℤ)) := by
  have h := congrArg (fun a : kernel zeroScalar ⟶ cokernel integerTriple =>
    a productZeroKernelUnit) (scalarProductConnecting_eq integerModule 3 0)
  change productBoundary productZeroKernelUnit =
    tripleProjection (-kernel.ι zeroScalar productZeroKernelUnit) at h
  simpa only [productZeroKernelUnit_ι, map_neg] using h

/-- The negative native product boundary has detector value two modulo three. -/
theorem productBoundary_readout :
    tripleDetector (productBoundary productZeroKernelUnit) = (2 : ZMod 3) := by
  rw [productBoundary_unit, map_neg, tripleDetector_projection]
  decide

/-- The product-boundary class is nonzero. -/
theorem productBoundary_unit_nonzero : productBoundary productZeroKernelUnit ≠ 0 := by
  intro h
  have hr := productBoundary_readout
  rw [h, map_zero] at hr
  exact (by decide : (0 : ZMod 3) ≠ 2) hr

/-- The original zero-kernel point is nonzero. -/
theorem productZeroKernelUnit_nonzero : productZeroKernelUnit ≠ 0 := by
  intro h
  apply productBoundary_unit_nonzero
  rw [h, map_zero]

/-- Replacing the negative native product boundary by the positive unit gives a wrong result. -/
theorem productBoundary_wrong_positive :
    productBoundary productZeroKernelUnit ≠ tripleProjection (1 : ℤ) := by
  intro h
  have hr := productBoundary_readout
  rw [h, tripleDetector_projection] at hr
  exact (by decide : (1 : ZMod 3) ≠ 2) hr

/-- The ordinary cokernel-row boundary and native product boundary have opposite actual signs. -/
theorem positive_and_negative_boundaries :
    productBoundary productZeroKernelUnit =
      -(tripleBoundary (tripleKernelLift (1 : ℤ))) := by
  rw [productBoundary_unit, tripleBoundary_unit]

/-- The two actual boundary readouts are distinct on their explicit unit source points. -/
theorem boundary_readouts_distinct :
    tripleDetector (tripleBoundary (tripleKernelLift (1 : ℤ))) ≠
      tripleDetector (productBoundary productZeroKernelUnit) := by
  rw [tripleBoundary_readout, productBoundary_readout]
  decide

/-- The signed scalar-product sequence containing this nonzero boundary is exact. -/
theorem productSequence_exact :
    (scalarProductDefectSequence integerModule 3 0).Exact :=
  scalarProductDefectSequence_exact integerModule 3 0

end MathlibExtTest.ScalarProductModThreeSign
