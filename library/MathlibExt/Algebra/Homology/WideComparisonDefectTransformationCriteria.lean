/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideKernelComparisonDefectTransformations
public import MathlibExt.Algebra.Homology.WideCokernelComparisonDefectTransformations
public import MathlibExt.Algebra.Homology.WideKernelRowTransformationCriteria
public import MathlibExt.Algebra.Homology.WideCokernelRowTransformationCriteria

/-!
# Original natural components earn invertibility of actual comparison defects

Native cokernel and kernel homology charts express each original defect
transformation as the actual homology map between invertible chart maps.
Epic, invertible and monic original natural components then earn its
invertibility. No comparison defect or row isomorphism is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F G : C ⥤ D) [Functor.PreservesZeroMorphisms F] [Functor.PreservesZeroMorphisms G]
  {X : C} {Y : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => G.obj (Y i))]
  [HasKernel (Pi.lift (fun i => F.map (f i)))]
  [HasKernel (Pi.lift (fun i => G.map (f i)))]
  [HasCokernel (wideJointKernelComparison F f K)]
  [HasCokernel (wideJointKernelComparison G f K)]
  [(wideKernelComparisonRow F f K).HasHomology]
  [(wideKernelComparisonRow G f K).HasHomology]

/-- Original kernel-defect transport is the actual native homology map in canonical charts. -/
theorem wideKernelComparisonDefectTransformation_eq_chart (a : F ⟶ G) :
    wideKernelComparisonDefectTransformation F G f K a =
      (wideKernelComparisonRow F f K).homologyIsoCokernelLift.inv ≫
        ShortComplex.homologyMap (wideKernelComparisonRowTransformation F G f K a) ≫
          (wideKernelComparisonRow G f K).homologyIsoCokernelLift.hom := by
  apply (cancel_epi (wideKernelComparisonRow F f K).homologyIsoCokernelLift.hom).mp
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
    wideKernelComparisonDefectTransformation_homology F G f K a

/-- Original epi, iso and mono components earn invertible actual kernel-defect transport. -/
theorem wideKernelComparisonDefectTransformation_isIso (a : F ⟶ G)
    [Epi (a.app (wideJointKernel f K))] [IsIso (a.app X)]
    (h : ∀ i, Mono (a.app (Y i))) :
    IsIso (wideKernelComparisonDefectTransformation F G f K a) := by
  letI := wideKernelRowTransformation_homology_isIso F G f K a h
  rw [wideKernelComparisonDefectTransformation_eq_chart]
  infer_instance

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => G.obj (Y i))]
  [HasCokernel (Sigma.desc (fun i => F.map (f i)))]
  [HasCokernel (Sigma.desc (fun i => G.map (f i)))]
  [HasKernel (wideJointCokernelComparison F f Q)]
  [HasKernel (wideJointCokernelComparison G f Q)]
  [(wideCokernelComparisonRow F f Q).HasHomology]
  [(wideCokernelComparisonRow G f Q).HasHomology]

/-- Original quotient-defect transport is the native homology map in the existing kernel charts. -/
theorem wideCokernelComparisonDefectTransformation_eq_chart (a : F ⟶ G) :
    wideCokernelComparisonDefectTransformation F G f Q a =
      (wideCokernelComparisonRow F f Q).homologyIsoKernelDesc.inv ≫
        ShortComplex.homologyMap (wideCokernelComparisonRowTransformation F G f Q a) ≫
          (wideCokernelComparisonRow G f Q).homologyIsoKernelDesc.hom := by
  apply (cancel_epi (wideCokernelComparisonRow F f Q).homologyIsoKernelDesc.hom).mp
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
    wideCokernelComparisonDefectTransformation_homology F G f Q a

/-- Original epi, iso and mono components earn invertible actual quotient-defect transport. -/
theorem wideCokernelComparisonDefectTransformation_isIso (a : F ⟶ G)
    [IsIso (a.app X)] [Mono (a.app (wideJointCokernel f Q))]
    (h : ∀ i, Epi (a.app (Y i))) :
    IsIso (wideCokernelComparisonDefectTransformation F G f Q a) := by
  letI := wideCokernelRowTransformation_homology_isIso F G f Q a h
  rw [wideCokernelComparisonDefectTransformation_eq_chart]
  infer_instance

end Cokernel

end CategoryTheory.Limits.JointEquations
