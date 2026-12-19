/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideFamilyComparisonRows
public import Mathlib.Algebra.Homology.ShortComplex.Basic

/-!
# Actual postcomposition compares the original kernel rows through the native product comparison

Map the original kernel comparison row under a zero-preserving functor.
Its original wide and common terms agree with the row of the composite
functor. Native piComparison gives the third component, and its actual
lift characteristic proves the row square. No product preservation is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD uE vE

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  (H : D ⥤ E) [Functor.PreservesZeroMorphisms H]
  {X : C} {Y : I → C} (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => H.obj (F.obj (Y i)))]

/-- Native product comparison gives the actual original postcomposed kernel-row morphism. -/
def wideKernelComparisonRowPostcompose :
    (wideKernelComparisonRow F f K).map H ⟶ wideKernelComparisonRow (F ⋙ H) f K where
  τ₁ := 𝟙 _
  τ₂ := 𝟙 _
  τ₃ := piComparison H (fun i => F.obj (Y i))
  comm₁₂ := by
    change 𝟙 _ ≫ H.map (F.map (wideJointKernelι f K)) =
      H.map (F.map (wideJointKernelι f K)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  comm₂₃ := by
    change 𝟙 _ ≫ Pi.lift (fun i => H.map (F.map (f i))) =
      H.map (Pi.lift (fun i => F.map (f i))) ≫ piComparison H (fun i => F.obj (Y i))
    rw [Category.id_comp]
    exact (map_lift_piComparison H (fun i => F.obj (Y i))
      (F.obj X) (fun i => F.map (f i))).symm

/-- Actual kernel-row postcomposition retains the original mapped wide-point identity. -/
theorem wideKernelComparisonRowPostcompose_τ₁ :
    (wideKernelComparisonRowPostcompose F H f K).τ₁ = 𝟙 _ := rfl

/-- Actual kernel-row postcomposition retains the original mapped common-source identity. -/
theorem wideKernelComparisonRowPostcompose_τ₂ :
    (wideKernelComparisonRowPostcompose F H f K).τ₂ = 𝟙 _ := rfl

/-- Actual postcomposition retains the native product comparison on the original target family. -/
theorem wideKernelComparisonRowPostcompose_τ₃ :
    (wideKernelComparisonRowPostcompose F H f K).τ₃ =
      piComparison H (fun i => F.obj (Y i)) := rfl

end CategoryTheory.Limits.JointEquations
