/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.EndomorphismRealization.TensorLossControls

/-!
# The identity matrix preserves the joint kernel under the same nonflat coefficients

For the identity endomorphism, both the original and coefficient-image joint
kernels are zero. Their actual comparison is therefore an isomorphism. This
is a preserved-kernel control for the same right-tensor coefficient functor
used in the Jordan and doubled-identity failures. The unit-induced
representative obstruction is nevertheless nonzero on the first basis class.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MixedComplex.EndomorphismRealization.IdentityControl

open IntegralMatrices IntegralTensorCoordinates TensorLossControls

/-- The actual original identity joint-cycle inclusion vanishes. -/
lemma original_joint_inclusion_zero :
    kernel.ι (jointCyclesArrow (mixed V identity) 0) = 0 := by
  rw [← jointKernelZeroIso_hom_ι, kernel_ι_eq_zero_of_mono, comp_zero]

/-- The coefficient identity joint-cycle inclusion vanishes because its B0 is the identity. -/
lemma target_joint_inclusion_zero :
    kernel.ι (jointCyclesArrow (F.mapMixedComplex.obj (mixed V identity)) 0) = 0 := by
  have h := jointCycles_ι_B (F.mapMixedComplex.obj (mixed V identity)) 0
  change kernel.ι (jointCyclesArrow (F.mapMixedComplex.obj (mixed V identity)) 0) ≫
    F.map identity = 0 at h
  rw [identity, F.map_id, Category.comp_id] at h
  exact h

/-- The identity endomorphism's original joint-cycle object has zero identity. -/
lemma original_joint_id_zero : 𝟙 (jointCycles (mixed V identity) 0) = 0 := by
  apply (cancel_mono (kernel.ι (jointCyclesArrow (mixed V identity) 0))).1
  rw [Category.id_comp, original_joint_inclusion_zero, zero_comp]

/-- Additivity carries that zero identity to the coefficient-image source. -/
lemma coefficient_source_id_zero : 𝟙 (F.obj (jointCycles (mixed V identity) 0)) = 0 := by
  have h := congrArg F.map original_joint_id_zero
  rw [F.map_id, F.map_zero] at h
  exact h

/-- The actual coefficient identity joint-cycle object has zero identity. -/
lemma target_joint_id_zero :
    𝟙 (jointCycles (F.mapMixedComplex.obj (mixed V identity)) 0) = 0 := by
  apply (cancel_mono
    (kernel.ι (jointCyclesArrow (F.mapMixedComplex.obj (mixed V identity)) 0))).1
  rw [Category.id_comp, target_joint_inclusion_zero, zero_comp]

/-- The actual identity-matrix joint-cycle comparison is an isomorphism. -/
def jointComparisonIso : F.obj (jointCycles (mixed V identity) 0) ≅
    jointCycles (F.mapMixedComplex.obj (mixed V identity)) 0 where
  hom := jointCyclesCoefficientComparison F (mixed V identity) 0
  inv := 0
  hom_inv_id := by
    rw [comp_zero, coefficient_source_id_zero]
  inv_hom_id := by
    rw [zero_comp, target_joint_id_zero]

/-- The primitive raw comparison itself is invertible in this preserved-kernel control. -/
instance jointComparison_isIso :
    IsIso (jointCyclesCoefficientComparison F (mixed V identity) 0) := by
  change IsIso jointComparisonIso.hom
  infer_instance

/-- The first identity-image coefficient vector is nonzero. -/
lemma unit_identity_first_ne_zero : unit.app V (identity first) ≠ 0 := by
  intro h
  have hv := unit_identity_first_value
  rw [h, map_zero] at hv
  have h₁ := congrArg Prod.fst hv
  norm_num at h₁

/-- The first identity basis class has a genuine nonzero original representative obstruction. -/
lemma obstruction_first_ne_zero : obstructionClass V identity first ≠ 0 := by
  intro h
  have hx := (obstructionClass_eq_zero_iff V identity first).mp h
  rw [identity_apply] at hx
  have h₁ := congrArg Prod.fst hx
  norm_num [first] at h₁

/-- The same coefficient unit retains that nonzero identity obstruction class. -/
lemma transported_obstruction_first_ne_zero :
    transportedObstructionClass F unit V identity first ≠ 0 := by
  intro h
  exact unit_identity_first_ne_zero
    ((transportedObstructionClass_eq_zero_iff F unit V identity first).mp h)

/-- Hence the identity unit-obstruction map is nonzero despite preserved joint kernels. -/
lemma unit_defectMap_ne_zero : coefficientUnitDefectMap F unit (mixed V identity) 0 ≠ 0 := by
  intro h
  have hv := congrArg (fun f => f (obstructionClass V identity first)) h
  change transportedObstructionClass F unit V identity first = 0 at hv
  exact transported_obstruction_first_ne_zero hv

end MixedComplex.EndomorphismRealization.IdentityControl
