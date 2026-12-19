/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideKernelComparisonRowPostcomposition
public import MathlibExt.Algebra.Homology.WideCokernelComparisonRowPostcomposition
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Weak original product and coproduct comparison conditions earn postcomposition homology

Monicity of the actual native product comparison suffices for the kernel
row. Epicity of the actual coproduct comparison suffices for the quotient
row. Their other components are original identities, so native
epi/iso/mono transport earns exactness equivalence and the actual homology
isomorphism. Neither preservation of products nor an exact-functor premise is used.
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
  [Mono (piComparison H (fun i => F.obj (Y i)))]

/-- Original native product-comparison monicity earns actual postcomposition-row exactness. -/
theorem wideKernelComparisonRowPostcompose_exact_iff :
    ((wideKernelComparisonRow F f K).map H).Exact ↔
      (wideKernelComparisonRow (F ⋙ H) f K).Exact := by
  let a := wideKernelComparisonRowPostcompose F H f K
  letI : Epi a.τ₁ := by dsimp only [a, wideKernelComparisonRowPostcompose]; infer_instance
  letI : IsIso a.τ₂ := by dsimp only [a, wideKernelComparisonRowPostcompose]; infer_instance
  letI : Mono a.τ₃ := by dsimp only [a, wideKernelComparisonRowPostcompose]; infer_instance
  exact ShortComplex.exact_iff_of_epi_of_isIso_of_mono a

/-- Original product-comparison monicity earns the actual postcomposition homology isomorphism. -/
theorem wideKernelComparisonRowPostcompose_homology_isIso
    [((wideKernelComparisonRow F f K).map H).HasHomology]
    [(wideKernelComparisonRow (F ⋙ H) f K).HasHomology] :
    IsIso (ShortComplex.homologyMap (wideKernelComparisonRowPostcompose F H f K)) := by
  let a := wideKernelComparisonRowPostcompose F H f K
  letI : Epi a.τ₁ := by dsimp only [a, wideKernelComparisonRowPostcompose]; infer_instance
  letI : IsIso a.τ₂ := by dsimp only [a, wideKernelComparisonRowPostcompose]; infer_instance
  letI : Mono a.τ₃ := by dsimp only [a, wideKernelComparisonRowPostcompose]; infer_instance
  exact ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono a

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => H.obj (F.obj (Y i)))]
  [Epi (sigmaComparison H (fun i => F.obj (Y i)))]

/-- Original coproduct-comparison epicity earns actual quotient-row exactness equivalence. -/
theorem wideCokernelComparisonRowPostcompose_exact_iff :
    (wideCokernelComparisonRow (F ⋙ H) f Q).Exact ↔
      ((wideCokernelComparisonRow F f Q).map H).Exact := by
  let a := wideCokernelComparisonRowPostcompose F H f Q
  letI : Epi a.τ₁ := by dsimp only [a, wideCokernelComparisonRowPostcompose]; infer_instance
  letI : IsIso a.τ₂ := by dsimp only [a, wideCokernelComparisonRowPostcompose]; infer_instance
  letI : Mono a.τ₃ := by dsimp only [a, wideCokernelComparisonRowPostcompose]; infer_instance
  exact ShortComplex.exact_iff_of_epi_of_isIso_of_mono a

/-- Original coproduct-comparison epicity earns the actual quotient-row homology isomorphism. -/
theorem wideCokernelComparisonRowPostcompose_homology_isIso
    [(wideCokernelComparisonRow (F ⋙ H) f Q).HasHomology]
    [((wideCokernelComparisonRow F f Q).map H).HasHomology] :
    IsIso (ShortComplex.homologyMap (wideCokernelComparisonRowPostcompose F H f Q)) := by
  let a := wideCokernelComparisonRowPostcompose F H f Q
  letI : Epi a.τ₁ := by dsimp only [a, wideCokernelComparisonRowPostcompose]; infer_instance
  letI : IsIso a.τ₂ := by dsimp only [a, wideCokernelComparisonRowPostcompose]; infer_instance
  letI : Mono a.τ₃ := by dsimp only [a, wideCokernelComparisonRowPostcompose]; infer_instance
  exact ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono a

end Cokernel

end CategoryTheory.Limits.JointEquations
