/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.EndomorphismRealization.Coefficients
public import MathlibExt.Algebra.Homology.MixedComplex.JointCyclesCoefficients
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The raw joint-cycle coefficient comparison is the native kernel comparison

The actual joint-kernel and coefficient-model charts identify the raw mixed
comparison with the native comparison for ker d. Both endpoint charts are
constructed isomorphisms. Thus zero of the raw comparison is exactly zero of
the native kernel comparison. No flatness, exactness or preservation of the
kernel is required for this identification.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂

namespace MixedComplex.EndomorphismRealization

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- The source chart carries coefficient images of ker d to coefficient images of joint cycles. -/
def coefficientJointSourceIso (F : C ⥤ D) [F.Additive] (V : C) (d : V ⟶ V) :
    F.obj (kernel d) ≅ F.obj (jointCycles (mixed V d) 0) :=
  (F.mapIso (jointKernelZeroIso V d)).symm

/-- The target chart carries actual coefficient joint cycles to ker F(d). -/
def coefficientJointTargetIso (F : C ⥤ D) [F.Additive] (V : C) (d : V ⟶ V) :
    jointCycles (F.mapMixedComplex.obj (mixed V d)) 0 ≅ kernel (F.map d) :=
  (jointCyclesFunctor D 0).mapIso (coefficientIso F V d) ≪≫
    jointKernelZeroIso (F.obj V) (F.map d)

/-- The raw comparison expressed in the actual two kernel charts. -/
def conjugatedJointComparison (F : C ⥤ D) [F.Additive] (V : C) (d : V ⟶ V) :
    F.obj (kernel d) ⟶ kernel (F.map d) :=
  (coefficientJointSourceIso F V d).hom ≫
    jointCyclesCoefficientComparison F (mixed V d) 0 ≫
      (coefficientJointTargetIso F V d).hom

/-- The inverse joint chart retains the original kernel inclusion. -/
lemma jointKernelZeroIso_inv_ι (V : C) (d : V ⟶ V) :
    (jointKernelZeroIso V d).inv ≫ kernel.ι (jointCyclesArrow (mixed V d) 0) =
      kernel.ι d := by
  rw [← jointKernelZeroIso_hom_ι, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The conjugated raw joint-cycle comparison is precisely the native kernel comparison. -/
lemma conjugatedJointComparison_eq (F : C ⥤ D) [F.Additive] (V : C) (d : V ⟶ V) :
    conjugatedJointComparison F V d = kernelComparison d F := by
  apply (cancel_mono (kernel.ι (F.map d))).1
  change (F.map (jointKernelZeroIso V d).inv ≫
      jointCyclesCoefficientComparison F (mixed V d) 0 ≫
      (jointCyclesMap (coefficientIso F V d).hom 0 ≫
        (jointKernelZeroIso (F.obj V) (F.map d)).hom)) ≫ kernel.ι (F.map d) = _
  calc
    _ = F.map (jointKernelZeroIso V d).inv ≫
        jointCyclesCoefficientComparison F (mixed V d) 0 ≫
        jointCyclesMap (coefficientIso F V d).hom 0 ≫
        kernel.ι (jointCyclesArrow (mixed (F.obj V) (F.map d)) 0) := by
      rw [Category.assoc, Category.assoc, jointKernelZeroIso_hom_ι]
    _ = F.map (jointKernelZeroIso V d).inv ≫
        jointCyclesCoefficientComparison F (mixed V d) 0 ≫
        kernel.ι (jointCyclesArrow (F.mapMixedComplex.obj (mixed V d)) 0) ≫
        (coefficientIso F V d).hom.underlying.f 0 := by
      rw [jointCyclesMap_ι]
    _ = F.map (jointKernelZeroIso V d).inv ≫
        F.map (kernel.ι (jointCyclesArrow (mixed V d) 0)) := by
      rw [coefficientIso_hom_f, Category.comp_id, jointCyclesCoefficientComparison_ι]
    _ = F.map (kernel.ι d) := by
      rw [← F.map_comp, jointKernelZeroIso_inv_ι]
    _ = kernelComparison d F ≫ kernel.ι (F.map d) := by
      rw [kernelComparison_comp_ι]

/-- The actual endpoint charts reflect zero of the raw joint comparison. -/
lemma conjugatedJointComparison_eq_zero_iff (F : C ⥤ D) [F.Additive]
    (V : C) (d : V ⟶ V) :
    conjugatedJointComparison F V d = 0 ↔
      jointCyclesCoefficientComparison F (mixed V d) 0 = 0 := by
  constructor
  · intro h
    apply (cancel_epi (coefficientJointSourceIso F V d).hom).1
    apply (cancel_mono (coefficientJointTargetIso F V d).hom).1
    change ((coefficientJointSourceIso F V d).hom ≫
        jointCyclesCoefficientComparison F (mixed V d) 0) ≫
        (coefficientJointTargetIso F V d).hom =
      ((coefficientJointSourceIso F V d).hom ≫ 0) ≫
        (coefficientJointTargetIso F V d).hom
    rw [Category.assoc]
    change conjugatedJointComparison F V d = _
    rw [h, comp_zero, zero_comp]
  · intro h
    unfold conjugatedJointComparison
    rw [h, zero_comp, comp_zero]

/-- Zero of the native kernel comparison is exactly zero of the actual mixed comparison. -/
lemma kernelComparison_eq_zero_iff_joint (F : C ⥤ D) [F.Additive]
    (V : C) (d : V ⟶ V) :
    kernelComparison d F = 0 ↔ jointCyclesCoefficientComparison F (mixed V d) 0 = 0 := by
  rw [← conjugatedJointComparison_eq]
  exact conjugatedJointComparison_eq_zero_iff F V d

/-- A monic original endomorphism has zero kernel comparison for any additive coefficients. -/
lemma kernelComparison_zero_of_mono (F : C ⥤ D) [F.Additive]
    (V : C) (d : V ⟶ V) [Mono d] : kernelComparison d F = 0 := by
  have hι : kernel.ι d = 0 := by
    apply (cancel_mono d).1
    rw [kernel.condition, zero_comp]
  apply (cancel_mono (kernel.ι (F.map d))).1
  rw [kernelComparison_comp_ι, hι, F.map_zero, zero_comp]

/-- Thus every monic original endomorphism has zero raw mixed comparison
under additive coefficients. -/
lemma jointComparison_zero_of_mono (F : C ⥤ D) [F.Additive]
    (V : C) (d : V ⟶ V) [Mono d] :
    jointCyclesCoefficientComparison F (mixed V d) 0 = 0 :=
  (kernelComparison_eq_zero_iff_joint F V d).mp (kernelComparison_zero_of_mono F V d)

end MixedComplex.EndomorphismRealization
