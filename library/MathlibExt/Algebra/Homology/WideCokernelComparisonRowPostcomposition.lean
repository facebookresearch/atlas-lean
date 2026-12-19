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
# Actual quotient-row postcomposition retains the native coproduct comparison

The row of the composite functor maps to the original quotient row mapped
under the second functor. Native sigmaComparison supplies the first
component. The original common and wide-quotient terms retain identity,
and the native descent equation proves the row square without coproduct preservation.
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
  {X : C} {Y : I → C} (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => H.obj (F.obj (Y i)))]

/-- Native coproduct comparison gives the actual original postcomposition quotient-row map. -/
def wideCokernelComparisonRowPostcompose :
    wideCokernelComparisonRow (F ⋙ H) f Q ⟶ (wideCokernelComparisonRow F f Q).map H where
  τ₁ := sigmaComparison H (fun i => F.obj (Y i))
  τ₂ := 𝟙 _
  τ₃ := 𝟙 _
  comm₁₂ := by
    change sigmaComparison H (fun i => F.obj (Y i)) ≫
        H.map (Sigma.desc (fun i => F.map (f i))) =
      Sigma.desc (fun i => H.map (F.map (f i))) ≫ 𝟙 _
    rw [Category.comp_id]
    exact sigmaComparison_map_desc H (fun i => F.obj (Y i))
      (F.obj X) (fun i => F.map (f i))
  comm₂₃ := by
    change 𝟙 _ ≫ H.map (F.map (wideJointCokernelπ f Q)) =
      H.map (F.map (wideJointCokernelπ f Q)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

/-- Actual postcomposition retains the native original image-family coproduct comparison. -/
theorem wideCokernelComparisonRowPostcompose_τ₁ :
    (wideCokernelComparisonRowPostcompose F H f Q).τ₁ =
      sigmaComparison H (fun i => F.obj (Y i)) := rfl

/-- Actual quotient-row postcomposition retains the original mapped common-target identity. -/
theorem wideCokernelComparisonRowPostcompose_τ₂ :
    (wideCokernelComparisonRowPostcompose F H f Q).τ₂ = 𝟙 _ := rfl

/-- Actual quotient-row postcomposition retains the original mapped wide-quotient identity. -/
theorem wideCokernelComparisonRowPostcompose_τ₃ :
    (wideCokernelComparisonRowPostcompose F H f Q).τ₃ = 𝟙 _ := rfl

end CategoryTheory.Limits.JointEquations
