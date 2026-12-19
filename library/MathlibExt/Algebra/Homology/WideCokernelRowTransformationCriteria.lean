/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideCokernelComparisonRowTransformations
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Structural original natural components earn quotient-row homology transport

Epic original image-family components, an invertible common-target component
and a monic original wide-quotient component give the actual native
epi/iso/mono row conditions. Native exactness and homology transport follow
without a supplied row or homology isomorphism.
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

/-- Original natural components earn exactness equivalence of actual quotient comparison rows. -/
theorem wideCokernelRowTransformation_exact_iff (a : F ⟶ G)
    [IsIso (a.app X)] [Mono (a.app (wideJointCokernel f Q))]
    (h : ∀ i, Epi (a.app (Y i))) :
    (wideCokernelComparisonRow F f Q).Exact ↔ (wideCokernelComparisonRow G f Q).Exact := by
  letI : ∀ i, Epi (a.app (Y i)) := h
  let b := wideCokernelComparisonRowTransformation F G f Q a
  letI : Epi b.τ₁ := by dsimp only [b, wideCokernelComparisonRowTransformation]; infer_instance
  letI : IsIso b.τ₂ := by dsimp only [b, wideCokernelComparisonRowTransformation]; infer_instance
  letI : Mono b.τ₃ := by dsimp only [b, wideCokernelComparisonRowTransformation]; infer_instance
  exact ShortComplex.exact_iff_of_epi_of_isIso_of_mono b

section Homology

variable [(wideCokernelComparisonRow F f Q).HasHomology]
  [(wideCokernelComparisonRow G f Q).HasHomology]

/-- Structural original image components earn the actual native quotient-row homology
isomorphism. -/
theorem wideCokernelRowTransformation_homology_isIso (a : F ⟶ G)
    [IsIso (a.app X)] [Mono (a.app (wideJointCokernel f Q))]
    (h : ∀ i, Epi (a.app (Y i))) :
    IsIso (ShortComplex.homologyMap (wideCokernelComparisonRowTransformation F G f Q a)) := by
  letI : ∀ i, Epi (a.app (Y i)) := h
  let b := wideCokernelComparisonRowTransformation F G f Q a
  letI : Epi b.τ₁ := by dsimp only [b, wideCokernelComparisonRowTransformation]; infer_instance
  letI : IsIso b.τ₂ := by dsimp only [b, wideCokernelComparisonRowTransformation]; infer_instance
  letI : Mono b.τ₃ := by dsimp only [b, wideCokernelComparisonRowTransformation]; infer_instance
  exact ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono b

end Homology

end CategoryTheory.Limits.JointEquations

