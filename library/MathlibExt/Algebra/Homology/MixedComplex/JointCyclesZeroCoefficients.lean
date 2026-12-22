/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.JointCyclesZero
public import MathlibExt.Algebra.Homology.MixedComplex.JointCyclesCoefficients
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Degree-zero joint-cycle comparison and preservation of the B kernel

The coefficient comparison of joint cycles agrees, through the degree-zero
charts, with the comparison for the kernel of B. Preserving that particular
kernel is sufficient for the joint-cycle comparison to be an isomorphism.
No exactness or preservation of arbitrary products is imposed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂

namespace MixedComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- The degree-zero joint-cycle chart identifies the coefficient and kernel comparisons. -/
lemma zeroJointKernelIso_coefficient_square (F : C ⥤ D) [F.Additive]
    (M : MixedComplex C) :
    F.map (zeroJointKernelIso M).hom ≫ jointCyclesCoefficientComparison F M 0 =
      kernelComparison (M.B 0) F ≫
        (zeroJointKernelIso (F.mapMixedComplex.obj M)).hom := by
  apply (cancel_mono
    (kernel.ι (jointCyclesArrow (F.mapMixedComplex.obj M) 0))).1
  rw [Category.assoc, jointCyclesCoefficientComparison_ι,
    Category.assoc, zeroJointKernelIso_hom_ι,
    ← F.map_comp, zeroJointKernelIso_hom_ι,
    kernelComparison_comp_ι]

/-- Preservation of the degree-zero B kernel makes joint-cycle comparison invertible. -/
lemma isIso_jointCyclesCoefficientComparison_zero (F : C ⥤ D) [F.Additive]
    (M : MixedComplex C) [PreservesLimit (parallelPair (M.B 0) 0) F] :
    IsIso (jointCyclesCoefficientComparison F M 0) := by
  let a := asIso (F.map (zeroJointKernelIso M).hom)
  let b := asIso (kernelComparison (M.B 0) F)
  let e := a.symm ≪≫ b ≪≫ zeroJointKernelIso (F.mapMixedComplex.obj M)
  have he : e.hom = jointCyclesCoefficientComparison F M 0 := by
    apply (cancel_epi (F.map (zeroJointKernelIso M).hom)).1
    change F.map (zeroJointKernelIso M).hom ≫
        (a.inv ≫ (b.hom ≫ (zeroJointKernelIso (F.mapMixedComplex.obj M)).hom)) =
      F.map (zeroJointKernelIso M).hom ≫ jointCyclesCoefficientComparison F M 0
    rw [← Category.assoc, a.hom_inv_id, Category.id_comp,
      zeroJointKernelIso_coefficient_square]
  rw [← he]
  infer_instance

end MixedComplex
