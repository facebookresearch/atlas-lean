/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.TensorEightFourNonprojectiveBoundary
public import MathlibExt.Algebra.Homology.CategoricalFourTermBoundaryHomSequence

/-!
# Nonzero Hom-sequence homology for a nonprojective tensor test object

The modulo-two test object kills the middle map of the modulo-four tensor boundary.
The boundary is epic, so its final homology quotient is zero. Both maps of the second
Hom row are therefore zero, and its native homology is the entire target Hom module.
The retained target kernel map gives an explicit nonzero class in this homology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits TensorEightFourNonprojectiveBoundary

namespace NonprojectiveTensorBoundaryHomology

local notation "L" => (linearCoyoneda ℤ (ModuleCat ℤ)).obj (Opposite.op M₂)
local notation "R" => S_exact.boundaryHomSequence T M₂
local notation "hc" => S_exact.boundaryHomSequence_isComplex T M₂
local notation "Q" => R.sc hc 1 (by decide)

/-- Every actual map from the test object into the boundary source has zero boundary value. -/
theorem every_test_boundary_zero (z : M₂ ⟶ cokernel (T.map u)) : z ≫ boundary = 0 := by
  let f := z ≫ inv (cokernel.π (T.map u))
  have h : z ≫ boundary ≫ kernel.ι (T.map q) = f ≫ T.map d := by
    dsimp only [f]
    rw [← S_exact.fourTermBoundaryTransport_π_ι T]
    simp only [boundary, Category.assoc, IsIso.inv_hom_id_assoc]
  apply (cancel_mono (kernel.ι (T.map q))).1
  rw [Category.assoc, h, test_map_middle_zero, zero_comp]

/-- The middle Hom arrow is zero by the explicit annihilator calculation. -/
theorem hom_middle_zero : R.map' 1 2 = 0 := by
  apply ModuleCat.hom_ext
  ext z
  change z ≫ boundary = 0
  exact every_test_boundary_zero z

/-- The last Hom arrow is zero because the actual boundary cokernel is zero. -/
theorem hom_last_zero : R.map' 2 3 = 0 := by
  change L.map (cokernel.π boundary ≫ (S_exact.secondMappedHomologyCokernelIso T).inv) = 0
  rw [cokernel.π_of_epi, zero_comp, L.map_zero]

/-- The target kernel map is nonzero because its original tensor representative is nonzero. -/
theorem targetKernel_ne_zero : targetKernel ≠ 0 := by
  intro h
  have hi := congrArg (fun f => f ≫ kernel.ι (T.map q)) h
  rw [targetKernel_ι, zero_comp] at hi
  exact targetRaw_ne_zero hi

/-- The native second Hom-row homology is its full target Hom module. -/
def homRowIsoTarget : Q.homology ≅ ModuleCat.of ℤ (M₂ ⟶ kernel (T.map q)) :=
  Q.asIsoHomologyι hom_last_zero ≪≫ Q.opcyclesIsoX₂ hom_middle_zero

/-- The original target kernel map gives a class in the chosen Hom-row homology. -/
def nonprojectiveHomClass : Q.homology := homRowIsoTarget.inv targetKernel

/-- Its target coordinate is the same original nonzero kernel map. -/
theorem nonprojectiveHomClass_coordinate :
    homRowIsoTarget.hom nonprojectiveHomClass = targetKernel := by
  exact homRowIsoTarget.toLinearEquiv.apply_symm_apply _

/-- The class is nonzero, showing genuine failure of exactness at the second Hom term. -/
theorem nonprojectiveHomClass_ne_zero : nonprojectiveHomClass ≠ 0 := by
  intro h
  have hi := congrArg homRowIsoTarget.hom h
  rw [nonprojectiveHomClass_coordinate, map_zero] at hi
  exact targetKernel_ne_zero hi

/-- The second Hom row is not exact despite the original exact row and epic tensor boundary. -/
theorem hom_second_not_exact : ¬Q.Exact := by
  intro h
  have hm : targetKernel ∈ LinearMap.range Q.f.hom := by
    rw [h.moduleCat_range_eq_ker]
    change targetKernel ≫
      (cokernel.π boundary ≫ (S_exact.secondMappedHomologyCokernelIso T).inv) = 0
    rw [← Category.assoc, targetKernel_obstruction_zero, zero_comp]
  rcases hm with ⟨z, hz⟩
  change z ≫ boundary = targetKernel at hz
  exact targetKernel_no_lift ⟨z, hz⟩

end NonprojectiveTensorBoundaryHomology
