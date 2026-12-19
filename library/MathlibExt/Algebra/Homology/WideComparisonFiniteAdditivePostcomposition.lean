/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideComparisonPostcompositionHomologyCriteria
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Arbitrary additive postfunctors retain finite comparison-row homology

Native additive functors preserve finite products and coproducts.
Their actual comparison maps therefore satisfy the weak component
criteria for the original rows. This gives exactness equivalence and
homology isomorphisms without asserting exactness of the postfunctor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD uE vE

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} [Finite I]
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  (H : D ⥤ E) [H.Additive]
  {X : C} {Y : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => H.obj (F.obj (Y i)))]

/-- Native finite-product preservation earns the actual original kernel-row isomorphism. -/
theorem wideKernelComparisonRowPostcompose_finite_additive_isIso :
    IsIso (wideKernelComparisonRowPostcompose F H f K) := by
  letI : Fintype I := Fintype.ofFinite I
  letI : IsIso (piComparison H (fun i => F.obj (Y i))) := inferInstance
  let a := wideKernelComparisonRowPostcompose F H f K
  letI : IsIso a.τ₁ := by dsimp only [a, wideKernelComparisonRowPostcompose]; infer_instance
  letI : IsIso a.τ₂ := by dsimp only [a, wideKernelComparisonRowPostcompose]; infer_instance
  letI : IsIso a.τ₃ := by dsimp only [a, wideKernelComparisonRowPostcompose]; infer_instance
  exact ShortComplex.isIso_of_isIso a

/-- Native finite-product preservation earns exactness equivalence of original postcomposed rows. -/
theorem wideKernelComparisonRowPostcompose_finite_additive_exact_iff :
    ((wideKernelComparisonRow F f K).map H).Exact ↔
      (wideKernelComparisonRow (F ⋙ H) f K).Exact := by
  letI : Fintype I := Fintype.ofFinite I
  letI : IsIso (piComparison H (fun i => F.obj (Y i))) := inferInstance
  exact wideKernelComparisonRowPostcompose_exact_iff F H f K

/-- Every additive postfunctor earns the actual finite kernel-row homology isomorphism. -/
theorem wideKernelComparisonRowPostcompose_finite_additive_homology_isIso
    [((wideKernelComparisonRow F f K).map H).HasHomology]
    [(wideKernelComparisonRow (F ⋙ H) f K).HasHomology] :
    IsIso (ShortComplex.homologyMap (wideKernelComparisonRowPostcompose F H f K)) := by
  letI : Fintype I := Fintype.ofFinite I
  letI : IsIso (piComparison H (fun i => F.obj (Y i))) := inferInstance
  exact wideKernelComparisonRowPostcompose_homology_isIso F H f K

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => H.obj (F.obj (Y i)))]

/-- Native finite-coproduct preservation earns the actual original quotient-row isomorphism. -/
theorem wideCokernelComparisonRowPostcompose_finite_additive_isIso :
    IsIso (wideCokernelComparisonRowPostcompose F H f Q) := by
  letI : Fintype I := Fintype.ofFinite I
  letI : IsIso (sigmaComparison H (fun i => F.obj (Y i))) := inferInstance
  let a := wideCokernelComparisonRowPostcompose F H f Q
  letI : IsIso a.τ₁ := by dsimp only [a, wideCokernelComparisonRowPostcompose]; infer_instance
  letI : IsIso a.τ₂ := by dsimp only [a, wideCokernelComparisonRowPostcompose]; infer_instance
  letI : IsIso a.τ₃ := by dsimp only [a, wideCokernelComparisonRowPostcompose]; infer_instance
  exact ShortComplex.isIso_of_isIso a

/-- Native finite-coproduct preservation earns original quotient-row exactness equivalence. -/
theorem wideCokernelComparisonRowPostcompose_finite_additive_exact_iff :
    (wideCokernelComparisonRow (F ⋙ H) f Q).Exact ↔
      ((wideCokernelComparisonRow F f Q).map H).Exact := by
  letI : Fintype I := Fintype.ofFinite I
  letI : IsIso (sigmaComparison H (fun i => F.obj (Y i))) := inferInstance
  exact wideCokernelComparisonRowPostcompose_exact_iff F H f Q

/-- Every additive postfunctor earns the actual finite quotient-row homology isomorphism. -/
theorem wideCokernelComparisonRowPostcompose_finite_additive_homology_isIso
    [(wideCokernelComparisonRow (F ⋙ H) f Q).HasHomology]
    [((wideCokernelComparisonRow F f Q).map H).HasHomology] :
    IsIso (ShortComplex.homologyMap (wideCokernelComparisonRowPostcompose F H f Q)) := by
  letI : Fintype I := Fintype.ofFinite I
  letI : IsIso (sigmaComparison H (fun i => F.obj (Y i))) := inferInstance
  exact wideCokernelComparisonRowPostcompose_homology_isIso F H f Q

end Cokernel

end CategoryTheory.Limits.JointEquations
