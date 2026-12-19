/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideComparisonPostcompositionLaws
public import MathlibExt.Algebra.Homology.WideComparisonFiniteAdditivePostcomposition

/-!
# Original postcomposition laws retain native homology under mixed functors

The original two-postfunctor row law descends through native homology.
For finite families, an additive first postfunctor earns an actual row
isomorphism. Any zero-preserving second postfunctor maps that isomorphism.
Its weak product or coproduct comparison condition then earns composite
homology transport, without exactness of either postfunctor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD uE vE uT vT

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  {T : Type uT} [Category.{vT} T] [HasZeroMorphisms T]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  (H : D ⥤ E) [Functor.PreservesZeroMorphisms H]
  (J : E ⥤ T) [Functor.PreservesZeroMorphisms J]
  {X : C} {Y : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => H.obj (F.obj (Y i)))]
  [HasProduct (fun i => J.obj (H.obj (F.obj (Y i))))]
  [((wideKernelComparisonRow F f K).map (H ⋙ J)).HasHomology]
  [((wideKernelComparisonRow (F ⋙ H) f K).map J).HasHomology]
  [(wideKernelComparisonRow (F ⋙ H ⋙ J) f K).HasHomology]

/-- Original successive kernel-row postcomposition gives the actual native homology composition. -/
theorem wideKernelComparisonRowPostcompose_homology_comp :
    ShortComplex.homologyMap
      (J.mapShortComplex.map (wideKernelComparisonRowPostcompose F H f K)) ≫
      ShortComplex.homologyMap (wideKernelComparisonRowPostcompose (F ⋙ H) J f K) =
        ShortComplex.homologyMap (wideKernelComparisonRowPostcompose F (H ⋙ J) f K) := by
  simpa only [ShortComplex.homologyMap_comp] using congrArg ShortComplex.homologyMap
    (wideKernelComparisonRowPostcompose_comp F H J f K)

/-- Finite additive first postcomposition and a weak second product condition earn actual H0. -/
theorem wideKernelComparisonRowPostcompose_mixed_homology_isIso
    [Finite I] [H.Additive]
    [Mono (piComparison J (fun i => H.obj (F.obj (Y i))))] :
    IsIso (ShortComplex.homologyMap
      (wideKernelComparisonRowPostcompose F (H ⋙ J) f K)) := by
  letI := wideKernelComparisonRowPostcompose_finite_additive_isIso F H f K
  letI : IsIso (J.mapShortComplex.map
      (wideKernelComparisonRowPostcompose F H f K)) := inferInstance
  letI := wideKernelComparisonRowPostcompose_homology_isIso (F ⋙ H) J f K
  rw [← wideKernelComparisonRowPostcompose_homology_comp F H J f K]
  infer_instance

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => H.obj (F.obj (Y i)))]
  [HasCoproduct (fun i => J.obj (H.obj (F.obj (Y i))))]
  [((wideCokernelComparisonRow F f Q).map (H ⋙ J)).HasHomology]
  [((wideCokernelComparisonRow (F ⋙ H) f Q).map J).HasHomology]
  [(wideCokernelComparisonRow (F ⋙ H ⋙ J) f Q).HasHomology]

/-- Original successive quotient-row postcomposition retains native homology composition. -/
theorem wideCokernelComparisonRowPostcompose_homology_comp :
    ShortComplex.homologyMap (wideCokernelComparisonRowPostcompose (F ⋙ H) J f Q) ≫
      ShortComplex.homologyMap
        (J.mapShortComplex.map (wideCokernelComparisonRowPostcompose F H f Q)) =
        ShortComplex.homologyMap (wideCokernelComparisonRowPostcompose F (H ⋙ J) f Q) := by
  simpa only [ShortComplex.homologyMap_comp] using congrArg ShortComplex.homologyMap
    (wideCokernelComparisonRowPostcompose_comp F H J f Q)

/-- Finite additive first postcomposition and a weak second coproduct condition earn actual H0. -/
theorem wideCokernelComparisonRowPostcompose_mixed_homology_isIso
    [Finite I] [H.Additive]
    [Epi (sigmaComparison J (fun i => H.obj (F.obj (Y i))))] :
    IsIso (ShortComplex.homologyMap
      (wideCokernelComparisonRowPostcompose F (H ⋙ J) f Q)) := by
  letI := wideCokernelComparisonRowPostcompose_finite_additive_isIso F H f Q
  letI : IsIso (J.mapShortComplex.map
      (wideCokernelComparisonRowPostcompose F H f Q)) := inferInstance
  letI := wideCokernelComparisonRowPostcompose_homology_isIso (F ⋙ H) J f Q
  rw [← wideCokernelComparisonRowPostcompose_homology_comp F H J f Q]
  infer_instance

end Cokernel

end CategoryTheory.Limits.JointEquations
