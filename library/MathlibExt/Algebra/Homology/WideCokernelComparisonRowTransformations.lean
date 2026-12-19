/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideFamilyComparisonRows
public import MathlibExt.Algebra.Homology.WideJointCokernelCoefficientMaps
public import Mathlib.Algebra.Homology.ShortComplex.Basic

/-!
# Actual natural transformations act on the original wide-quotient comparison rows

Original natural components act on the target-family coproduct, common
target and mapped joint quotient. Both original row squares follow from
native naturality. Their identity and composition use the actual
components, without a supplied row or homology isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F G : C ⥤ D) [Functor.PreservesZeroMorphisms F] [Functor.PreservesZeroMorphisms G]
  {X : C} {Y : I → C} (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => G.obj (Y i))]

/-- Actual natural components give the native original quotient comparison-row morphism. -/
def wideCokernelComparisonRowTransformation (a : F ⟶ G) :
    wideCokernelComparisonRow F f Q ⟶ wideCokernelComparisonRow G f Q where
  τ₁ := Sigma.map (fun i => a.app (Y i))
  τ₂ := a.app X
  τ₃ := a.app (wideJointCokernel f Q)
  comm₁₂ := by
    exact (familyCoproduct_coefficient_square _ _ _ _ (fun i => a.naturality (f i))).symm
  comm₂₃ := (a.naturality (wideJointCokernelπ f Q)).symm

/-- The actual quotient-row transformation retains its original common-target component. -/
theorem wideCokernelComparisonRowTransformation_τ₂ (a : F ⟶ G) :
    (wideCokernelComparisonRowTransformation F G f Q a).τ₂ = a.app X := rfl

/-- The actual native row map retains the original joint-quotient natural component. -/
theorem wideCokernelComparisonRowTransformation_τ₃ (a : F ⟶ G) :
    (wideCokernelComparisonRowTransformation F G f Q a).τ₃ =
      a.app (wideJointCokernel f Q) := rfl

/-- Actual identity natural components give the original identity quotient comparison-row map. -/
theorem wideCokernelComparisonRowTransformation_id :
    wideCokernelComparisonRowTransformation F F f Q (𝟙 F) = 𝟙 _ := by
  apply ShortComplex.hom_ext
  · change Sigma.map (fun i => 𝟙 (F.obj (Y i))) = 𝟙 _
    exact Sigma.map_id
  · rfl
  · rfl

section Composition

variable (H : C ⥤ D) [Functor.PreservesZeroMorphisms H]
  [HasCoproduct (fun i => H.obj (Y i))]

/-- Actual natural-transformation composition retains original quotient comparison-row transport. -/
theorem wideCokernelComparisonRowTransformation_comp (a : F ⟶ G) (b : G ⟶ H) :
    wideCokernelComparisonRowTransformation F G f Q a ≫
      wideCokernelComparisonRowTransformation G H f Q b =
        wideCokernelComparisonRowTransformation F H f Q (a ≫ b) := by
  apply ShortComplex.hom_ext
  · change Sigma.map (fun i => a.app (Y i)) ≫ Sigma.map (fun i => b.app (Y i)) = _
    exact Sigma.map_comp_map _ _
  · rfl
  · rfl

end Composition

end CategoryTheory.Limits.JointEquations

