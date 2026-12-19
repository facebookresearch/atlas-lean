/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideKernelComparisonRowTransformations
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Structural original natural components earn kernel-row homology transport

An epic original wide-point component, invertible original common-source
component and monic target-family components give the actual native
epi/iso/mono row conditions. Native exactness and homology transport follow.
No row or homology isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F G : C ⥤ D) [Functor.PreservesZeroMorphisms F] [Functor.PreservesZeroMorphisms G]
  {X : C} {Y : I → C} (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => G.obj (Y i))]

/-- Original natural components earn exactness equivalence of the actual kernel comparison rows. -/
theorem wideKernelRowTransformation_exact_iff (a : F ⟶ G)
    [Epi (a.app (wideJointKernel f K))] [IsIso (a.app X)]
    (h : ∀ i, Mono (a.app (Y i))) :
    (wideKernelComparisonRow F f K).Exact ↔ (wideKernelComparisonRow G f K).Exact := by
  letI : ∀ i, Mono (a.app (Y i)) := h
  let b := wideKernelComparisonRowTransformation F G f K a
  letI : Epi b.τ₁ := by dsimp only [b, wideKernelComparisonRowTransformation]; infer_instance
  letI : IsIso b.τ₂ := by dsimp only [b, wideKernelComparisonRowTransformation]; infer_instance
  letI : Mono b.τ₃ := by dsimp only [b, wideKernelComparisonRowTransformation]; infer_instance
  exact ShortComplex.exact_iff_of_epi_of_isIso_of_mono b

section Homology

variable [(wideKernelComparisonRow F f K).HasHomology]
  [(wideKernelComparisonRow G f K).HasHomology]

/-- Structural original components earn the actual native kernel-row homology isomorphism. -/
theorem wideKernelRowTransformation_homology_isIso (a : F ⟶ G)
    [Epi (a.app (wideJointKernel f K))] [IsIso (a.app X)]
    (h : ∀ i, Mono (a.app (Y i))) :
    IsIso (ShortComplex.homologyMap (wideKernelComparisonRowTransformation F G f K a)) := by
  letI : ∀ i, Mono (a.app (Y i)) := h
  let b := wideKernelComparisonRowTransformation F G f K a
  letI : Epi b.τ₁ := by dsimp only [b, wideKernelComparisonRowTransformation]; infer_instance
  letI : IsIso b.τ₂ := by dsimp only [b, wideKernelComparisonRowTransformation]; infer_instance
  letI : Mono b.τ₃ := by dsimp only [b, wideKernelComparisonRowTransformation]; infer_instance
  exact ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono b

end Homology

end CategoryTheory.Limits.JointEquations

