/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideComparisonPostcompositionHomologyCriteria
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Actual postcomposition transports the native mapped-row defects

Use the actual kernel lift of the mapped original row, or its actual
cokernel descent. Chosen native left and right homology data give the
postcomposition defect maps and their characteristic chart equations.
Weak native product or coproduct component conditions earn invertibility.
No identification with the postfunctor applied to an original defect is assumed.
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
  {X : C} {Y : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => H.obj (F.obj (Y i)))]
  [HasKernel (((wideKernelComparisonRow F f K).map H).g)]
  [HasCokernel (kernel.lift ((wideKernelComparisonRow F f K).map H).g
    ((wideKernelComparisonRow F f K).map H).f ((wideKernelComparisonRow F f K).map H).zero)]
  [HasKernel (Pi.lift (fun i => H.map (F.map (f i))))]
  [HasCokernel (wideJointKernelComparison (F ⋙ H) f K)]

/-- Native chosen left homology transports the actual mapped-row comparison cokernel. -/
def wideKernelComparisonPostcomposeDefectMap :
    cokernel (kernel.lift ((wideKernelComparisonRow F f K).map H).g
      ((wideKernelComparisonRow F f K).map H).f ((wideKernelComparisonRow F f K).map H).zero) ⟶
      cokernel (wideJointKernelComparison (F ⋙ H) f K) :=
  ShortComplex.leftHomologyMap' (wideKernelComparisonRowPostcompose F H f K)
    (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
      ((wideKernelComparisonRow F f K).map H))
    (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
      (wideKernelComparisonRow (F ⋙ H) f K))

variable [((wideKernelComparisonRow F f K).map H).HasHomology]
  [(wideKernelComparisonRow (F ⋙ H) f K).HasHomology]

/-- Original postcomposition defect maps retain the actual native cokernel homology charts. -/
theorem wideKernelComparisonPostcomposeDefectMap_homology :
    ((wideKernelComparisonRow F f K).map H).homologyIsoCokernelLift.hom ≫
      wideKernelComparisonPostcomposeDefectMap F H f K =
        ShortComplex.homologyMap (wideKernelComparisonRowPostcompose F H f K) ≫
          (wideKernelComparisonRow (F ⋙ H) f K).homologyIsoCokernelLift.hom :=
  ShortComplex.LeftHomologyData.leftHomologyIso_hom_naturality
    (wideKernelComparisonRowPostcompose F H f K)
    (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
      ((wideKernelComparisonRow F f K).map H))
    (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
      (wideKernelComparisonRow (F ⋙ H) f K))

/-- Weak original product comparison monicity earns actual mapped-row defect invertibility. -/
theorem wideKernelComparisonPostcomposeDefectMap_isIso
    [Mono (piComparison H (fun i => F.obj (Y i)))] :
    IsIso (wideKernelComparisonPostcomposeDefectMap F H f K) := by
  letI := wideKernelComparisonRowPostcompose_homology_isIso F H f K
  have hm : wideKernelComparisonPostcomposeDefectMap F H f K =
      ((wideKernelComparisonRow F f K).map H).homologyIsoCokernelLift.inv ≫
        ShortComplex.homologyMap (wideKernelComparisonRowPostcompose F H f K) ≫
          (wideKernelComparisonRow (F ⋙ H) f K).homologyIsoCokernelLift.hom := by
    apply (cancel_epi ((wideKernelComparisonRow F f K).map H).homologyIsoCokernelLift.hom).mp
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
      wideKernelComparisonPostcomposeDefectMap_homology F H f K
  rw [hm]
  infer_instance

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => H.obj (F.obj (Y i)))]
  [HasCokernel (((wideCokernelComparisonRow F f Q).map H).f)]
  [HasKernel (cokernel.desc ((wideCokernelComparisonRow F f Q).map H).f
    ((wideCokernelComparisonRow F f Q).map H).g ((wideCokernelComparisonRow F f Q).map H).zero)]
  [HasCokernel (Sigma.desc (fun i => H.map (F.map (f i))))]
  [HasKernel (wideJointCokernelComparison (F ⋙ H) f Q)]

/-- Native chosen right homology transports the actual composite quotient-comparison kernel. -/
def wideCokernelComparisonPostcomposeDefectMap :
    kernel (wideJointCokernelComparison (F ⋙ H) f Q) ⟶
      kernel (cokernel.desc ((wideCokernelComparisonRow F f Q).map H).f
        ((wideCokernelComparisonRow F f Q).map H).g
        ((wideCokernelComparisonRow F f Q).map H).zero) :=
  ShortComplex.rightHomologyMap' (wideCokernelComparisonRowPostcompose F H f Q)
    (ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
      (wideCokernelComparisonRow (F ⋙ H) f Q))
    (ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
      ((wideCokernelComparisonRow F f Q).map H))

variable [((wideCokernelComparisonRow F f Q).map H).HasHomology]
  [(wideCokernelComparisonRow (F ⋙ H) f Q).HasHomology]

/-- Actual quotient postcomposition retains the original native kernel homology charts. -/
theorem wideCokernelComparisonPostcomposeDefectMap_homology :
    (wideCokernelComparisonRow (F ⋙ H) f Q).homologyIsoKernelDesc.hom ≫
      wideCokernelComparisonPostcomposeDefectMap F H f Q =
        ShortComplex.homologyMap (wideCokernelComparisonRowPostcompose F H f Q) ≫
          ((wideCokernelComparisonRow F f Q).map H).homologyIsoKernelDesc.hom :=
  ShortComplex.RightHomologyData.rightHomologyIso_hom_naturality
    (wideCokernelComparisonRowPostcompose F H f Q)
    (ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
      (wideCokernelComparisonRow (F ⋙ H) f Q))
    (ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
      ((wideCokernelComparisonRow F f Q).map H))

/-- Weak original coproduct comparison epicity earns actual mapped quotient-defect invertibility. -/
theorem wideCokernelComparisonPostcomposeDefectMap_isIso
    [Epi (sigmaComparison H (fun i => F.obj (Y i)))] :
    IsIso (wideCokernelComparisonPostcomposeDefectMap F H f Q) := by
  letI := wideCokernelComparisonRowPostcompose_homology_isIso F H f Q
  have hm : wideCokernelComparisonPostcomposeDefectMap F H f Q =
      (wideCokernelComparisonRow (F ⋙ H) f Q).homologyIsoKernelDesc.inv ≫
        ShortComplex.homologyMap (wideCokernelComparisonRowPostcompose F H f Q) ≫
          ((wideCokernelComparisonRow F f Q).map H).homologyIsoKernelDesc.hom := by
    apply (cancel_epi (wideCokernelComparisonRow (F ⋙ H) f Q).homologyIsoKernelDesc.hom).mp
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
      wideCokernelComparisonPostcomposeDefectMap_homology F H f Q
  rw [hm]
  infer_instance

end Cokernel

end CategoryTheory.Limits.JointEquations
