/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.FinitePushoutFourTermBoundaryLoss
public import MathlibExt.Algebra.Homology.ModuleFourTermBoundaryLiftFibers

/-!
# Homology and lift ambiguity of the finite pushout discrepancy

The nonzero difference class in the finite pushout lies in the actual boundary kernel.
The first mapped homology chart retains this class in native opcycles. The second mapped
homology is zero, so every last-kernel class lifts, while the zero lift fiber is nontrivial.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits FinitePushoutFourTermBoundaryLoss

namespace FinitePushoutBoundaryHomology

/-- The pushout discrepancy defines an element of the chosen categorical boundary kernel. -/
def kernelClass : kernel comparison :=
  (ModuleCat.kernelIsoKer comparison).inv
    ⟨discrepancyClass, discrepancyClass_comparison_zero⟩

/-- The chosen kernel inclusion retains the original nonzero quotient discrepancy. -/
theorem kernelClass_ι : (kernel.ι comparison) kernelClass = discrepancyClass := by
  exact congrArg
    (fun f : ModuleCat.of ℤ (LinearMap.ker comparison.hom) ⟶ cokernel aggregateFirst =>
      f ⟨discrepancyClass, discrepancyClass_comparison_zero⟩)
    (ModuleCat.kernelIsoKer_inv_kernel_ι comparison)

/-- The actual kernel class is nonzero. -/
theorem kernelClass_ne_zero : kernelClass ≠ 0 := by
  intro h
  have hi := congrArg (kernel.ι comparison) h
  rw [kernelClass_ι, map_zero] at hi
  exact discrepancyClass_ne_zero hi

/-- The first mapped homology has the actual discrepancy as its kernel coordinate. -/
def homologyClass : ((spanSequence_exact.sc' 0 1 2).map H).homology :=
  (spanSequence_exact.firstMappedHomologyKernelIso H).inv kernelClass

/-- The first mapped homology class is nonzero because its kernel coordinate is. -/
theorem homologyClass_ne_zero : homologyClass ≠ 0 := by
  let e := (spanSequence_exact.firstMappedHomologyKernelIso H).toLinearEquiv
  intro h
  have he := congrArg e h
  have hk : kernelClass = 0 := by
    change e (e.symm kernelClass) = 0 at he
    rw [e.apply_symm_apply] at he
    exact he
  exact kernelClass_ne_zero hk

/-- The native homology inclusion reads the same discrepancy in mapped opcycles. -/
theorem homologyClass_opcycles :
    ((spanSequence_exact.sc' 0 1 2).map H).homologyι homologyClass =
      ((spanSequence_exact.sc' 0 1 2).map H).opcyclesIsoCokernel.inv discrepancyClass := by
  have h := congrArg
    (fun f : kernel comparison ⟶ ((spanSequence_exact.sc' 0 1 2).map H).opcycles =>
      f kernelClass)
    (spanSequence_exact.firstMappedHomologyKernelIso_inv_homologyι H)
  change _ = ((spanSequence_exact.sc' 0 1 2).map H).opcyclesIsoCokernel.inv
    ((kernel.ι comparison) kernelClass) at h
  rw [kernelClass_ι] at h
  exact h

/-- The second mapped homology is zero because the aggregate boundary is epic. -/
theorem second_homology_isZero : IsZero ((spanSequence_exact.sc' 1 2 3).map H).homology := by
  let e := spanSequence_exact.secondMappedHomologyCokernelIso H
  have hc : IsZero (cokernel comparison) := isZero_cokernel_of_epi comparison
  apply (IsZero.iff_id_eq_zero _).2
  have he : e.hom = 0 := hc.eq_of_tgt e.hom 0
  rw [← e.hom_inv_id, he, zero_comp]

/-- Every actual last-kernel class has zero native second-homology obstruction. -/
theorem obstruction_all_zero (y : kernel aggregateLast) :
    spanSequence_exact.boundaryObstruction H y = 0 := by
  exact congrArg (fun f => f y)
    (second_homology_isZero.eq_of_tgt (spanSequence_exact.boundaryObstruction H) 0)

/-- Every last-kernel class lifts through the actual aggregate boundary. -/
theorem exists_lift (y : kernel aggregateLast) :
    ∃ z : cokernel aggregateFirst, comparison z = y :=
  (spanSequence_exact.boundaryObstruction_zero_iff_lift H y).1 (obstruction_all_zero y)

/-- The zero lift fiber is nontrivial: zero and the discrepancy are distinct actual lifts. -/
theorem zero_lift_fiber_not_subsingleton :
    ¬Subsingleton { z : cokernel aggregateFirst // comparison z = 0 } := by
  intro h
  letI := h
  have he : (⟨discrepancyClass, discrepancyClass_comparison_zero⟩ :
      { z : cokernel aggregateFirst // comparison z = 0 }) = ⟨0, map_zero comparison⟩ :=
    Subsingleton.elim _ _
  exact discrepancyClass_ne_zero (congrArg Subtype.val he)

end FinitePushoutBoundaryHomology
