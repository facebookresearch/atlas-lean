/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideComparisonReindexTransformationCubes
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Actual equation coverage reflects vanishing of original natural homology maps

The earned arbitrary-selection row cube descends to native homology.
Surjective coverage makes the original reindex homology maps invertible
through their structural components. Cancelling those maps reflects
vanishing of the actual natural homology coefficient. No desired
reindex or homology isomorphism is supplied as an assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w w' uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {J : Type w'}
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F G : C ⥤ D) [Functor.PreservesZeroMorphisms F] [Functor.PreservesZeroMorphisms G]
  {X : C} {Y : I → C} (r : J → I)

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasWidePullback X (fun j => (K (r j)).pt) (fun j => (K (r j)).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun j => F.obj (Y (r j)))]
  [HasProduct (fun i => G.obj (Y i))] [HasProduct (fun j => G.obj (Y (r j)))]
  [(wideKernelComparisonRow F f K).HasHomology]
  [(wideKernelComparisonRow G f K).HasHomology]
  [(wideKernelComparisonRow F (fun j => f (r j)) (fun j => K (r j))).HasHomology]
  [(wideKernelComparisonRow G (fun j => f (r j)) (fun j => K (r j))).HasHomology]

/-- Actual arbitrary equation selection retains the original natural homology coefficient cube. -/
theorem wideKernelComparisonHomology_reindex_transformation_cube
    (hK : ∀ i, IsLimit (K i)) (a : F ⟶ G) :
    ShortComplex.homologyMap (wideKernelComparisonRowReindex F f K r hK) ≫
      ShortComplex.homologyMap (wideKernelComparisonRowTransformation F G
        (fun j => f (r j)) (fun j => K (r j)) a) =
      ShortComplex.homologyMap (wideKernelComparisonRowTransformation F G f K a) ≫
        ShortComplex.homologyMap (wideKernelComparisonRowReindex G f K r hK) := by
  simpa only [ShortComplex.homologyMap_comp] using congrArg ShortComplex.homologyMap
    (wideKernelComparisonRow_reindex_transformation_cube F G r f K hK a)

/-- Actual surjective equation coverage reflects vanishing of the original natural homology map. -/
theorem wideKernelComparisonHomology_reindex_zero_iff
    (hK : ∀ i, IsLimit (K i)) (hr : Function.Surjective r) (a : F ⟶ G) :
    ShortComplex.homologyMap (wideKernelComparisonRowTransformation F G f K a) = 0 ↔
      ShortComplex.homologyMap (wideKernelComparisonRowTransformation F G
        (fun j => f (r j)) (fun j => K (r j)) a) = 0 := by
  letI := wideKernelComparisonRowReindex_homology_isIso F f K r hK hr
  letI := wideKernelComparisonRowReindex_homology_isIso G f K r hK hr
  have hc := wideKernelComparisonHomology_reindex_transformation_cube F G r f K hK a
  constructor
  · intro h
    apply (cancel_epi
      (ShortComplex.homologyMap (wideKernelComparisonRowReindex F f K r hK))).mp
    exact hc.trans (by rw [h, zero_comp, comp_zero])
  · intro h
    apply (cancel_mono
      (ShortComplex.homologyMap (wideKernelComparisonRowReindex G f K r hK))).mp
    exact hc.symm.trans (by rw [h, comp_zero, zero_comp])

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasWidePushout X (fun j => (Q (r j)).pt) (fun j => (Q (r j)).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun j => F.obj (Y (r j)))]
  [HasCoproduct (fun i => G.obj (Y i))] [HasCoproduct (fun j => G.obj (Y (r j)))]
  [(wideCokernelComparisonRow F f Q).HasHomology]
  [(wideCokernelComparisonRow G f Q).HasHomology]
  [(wideCokernelComparisonRow F (fun j => f (r j)) (fun j => Q (r j))).HasHomology]
  [(wideCokernelComparisonRow G (fun j => f (r j)) (fun j => Q (r j))).HasHomology]

/-- Actual image selection retains its original natural homology coefficient cube. -/
theorem wideCokernelComparisonHomology_reindex_transformation_cube
    (hQ : ∀ i, IsColimit (Q i)) (a : F ⟶ G) :
    ShortComplex.homologyMap (wideCokernelComparisonRowReindex F f Q r hQ) ≫
      ShortComplex.homologyMap (wideCokernelComparisonRowTransformation F G f Q a) =
      ShortComplex.homologyMap (wideCokernelComparisonRowTransformation F G
        (fun j => f (r j)) (fun j => Q (r j)) a) ≫
        ShortComplex.homologyMap (wideCokernelComparisonRowReindex G f Q r hQ) := by
  simpa only [ShortComplex.homologyMap_comp] using congrArg ShortComplex.homologyMap
    (wideCokernelComparisonRow_reindex_transformation_cube F G r f Q hQ a)

/-- Actual surjective image coverage reflects vanishing of the original natural homology map. -/
theorem wideCokernelComparisonHomology_reindex_zero_iff
    (hQ : ∀ i, IsColimit (Q i)) (hr : Function.Surjective r) (a : F ⟶ G) :
    ShortComplex.homologyMap (wideCokernelComparisonRowTransformation F G f Q a) = 0 ↔
      ShortComplex.homologyMap (wideCokernelComparisonRowTransformation F G
        (fun j => f (r j)) (fun j => Q (r j)) a) = 0 := by
  letI := wideCokernelComparisonRowReindex_homology_isIso F f Q r hQ hr
  letI := wideCokernelComparisonRowReindex_homology_isIso G f Q r hQ hr
  have hc := wideCokernelComparisonHomology_reindex_transformation_cube F G r f Q hQ a
  constructor
  · intro h
    apply (cancel_mono
      (ShortComplex.homologyMap (wideCokernelComparisonRowReindex G f Q r hQ))).mp
    exact hc.symm.trans (by rw [h, comp_zero, zero_comp])
  · intro h
    apply (cancel_epi
      (ShortComplex.homologyMap (wideCokernelComparisonRowReindex F f Q r hQ))).mp
    exact hc.trans (by rw [h, zero_comp, comp_zero])

end Cokernel

end CategoryTheory.Limits.JointEquations
