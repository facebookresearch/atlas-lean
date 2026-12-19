/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideComparisonPostcompositionCoefficientCubes
public import MathlibExt.Algebra.Homology.WideComparisonPostcompositionHomologyCriteria
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Native local preserved-homology charts retain original wide-row postcomposition

For the actual original row, reuse native mapHomologyIso under its local
preserved-left-homology condition. The kernel transport uses its inverse
followed by the actual product-comparison row homology map. The quotient
transport has the dual direction. Weak original product or coproduct
conditions earn invertibility; native chart naturality and the earned
coefficient cube prove the original coefficient transport equation.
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
  {X X' : C} {Y Y' : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => H.obj (F.obj (Y i)))]
  [(wideKernelComparisonRow F f K).HasHomology]
  [((wideKernelComparisonRow F f K).map H).HasHomology]
  [(wideKernelComparisonRow (F ⋙ H) f K).HasHomology]
  [H.PreservesLeftHomologyOf (wideKernelComparisonRow F f K)]

/-- The existing native local homology chart gives original kernel-row postcomposition transport. -/
def wideKernelComparisonLocalHomologyTransport :
    H.obj (wideKernelComparisonRow F f K).homology ⟶
      (wideKernelComparisonRow (F ⋙ H) f K).homology :=
  ((wideKernelComparisonRow F f K).mapHomologyIso H).inv ≫
    ShortComplex.homologyMap (wideKernelComparisonRowPostcompose F H f K)

/-- Original product-comparison monicity earns invertibility of the actual local transport. -/
theorem wideKernelComparisonLocalHomologyTransport_isIso
    [Mono (piComparison H (fun i => F.obj (Y i)))] :
    IsIso (wideKernelComparisonLocalHomologyTransport F H f K) := by
  letI := wideKernelComparisonRowPostcompose_homology_isIso F H f K
  unfold wideKernelComparisonLocalHomologyTransport
  infer_instance

variable (g : ∀ i, X' ⟶ Y' i) (L : ∀ i, KernelFork (g i))
  [HasWidePullback X' (fun i => (L i).pt) (fun i => (L i).ι)]
  [HasProduct (fun i => F.obj (Y' i))] [HasProduct (fun i => H.obj (F.obj (Y' i)))]
  [(wideKernelComparisonRow F g L).HasHomology]
  [((wideKernelComparisonRow F g L).map H).HasHomology]
  [(wideKernelComparisonRow (F ⋙ H) g L).HasHomology]
  [H.PreservesLeftHomologyOf (wideKernelComparisonRow F g L)]

/-- Actual native local kernel-row homology transport retains original independent coefficients. -/
theorem wideKernelComparisonLocalHomologyTransport_coefficient
    (hL : ∀ i, IsLimit (L i)) (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i)
    (w : ∀ i, f i ≫ q i = p ≫ g i) :
    H.map (ShortComplex.homologyMap (wideKernelComparisonRowMap F f K g L hL p q w)) ≫
      wideKernelComparisonLocalHomologyTransport F H g L =
        wideKernelComparisonLocalHomologyTransport F H f K ≫
          ShortComplex.homologyMap (wideKernelComparisonRowMap (F ⋙ H) f K g L hL p q w) := by
  unfold wideKernelComparisonLocalHomologyTransport
  rw [← Category.assoc, ShortComplex.mapHomologyIso_inv_naturality, Category.assoc,
    ← ShortComplex.homologyMap_comp, wideKernelComparisonRowPostcompose_coefficient_cube,
    ShortComplex.homologyMap_comp, ← Category.assoc]

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => H.obj (F.obj (Y i)))]
  [(wideCokernelComparisonRow F f Q).HasHomology]
  [((wideCokernelComparisonRow F f Q).map H).HasHomology]
  [(wideCokernelComparisonRow (F ⋙ H) f Q).HasHomology]
  [H.PreservesLeftHomologyOf (wideCokernelComparisonRow F f Q)]

/-- The native local homology chart retains original quotient-row postcomposition transport. -/
def wideCokernelComparisonLocalHomologyTransport :
    (wideCokernelComparisonRow (F ⋙ H) f Q).homology ⟶
      H.obj (wideCokernelComparisonRow F f Q).homology :=
  ShortComplex.homologyMap (wideCokernelComparisonRowPostcompose F H f Q) ≫
    ((wideCokernelComparisonRow F f Q).mapHomologyIso H).hom

/-- Original coproduct-comparison epicity earns invertibility of actual local quotient transport. -/
theorem wideCokernelComparisonLocalHomologyTransport_isIso
    [Epi (sigmaComparison H (fun i => F.obj (Y i)))] :
    IsIso (wideCokernelComparisonLocalHomologyTransport F H f Q) := by
  letI := wideCokernelComparisonRowPostcompose_homology_isIso F H f Q
  unfold wideCokernelComparisonLocalHomologyTransport
  infer_instance

variable (g : ∀ i, Y' i ⟶ X') (S : ∀ i, CokernelCofork (g i))
  [HasWidePushout X' (fun i => (S i).pt) (fun i => (S i).π)]
  [HasCoproduct (fun i => F.obj (Y' i))] [HasCoproduct (fun i => H.obj (F.obj (Y' i)))]
  [(wideCokernelComparisonRow F g S).HasHomology]
  [((wideCokernelComparisonRow F g S).map H).HasHomology]
  [(wideCokernelComparisonRow (F ⋙ H) g S).HasHomology]
  [H.PreservesLeftHomologyOf (wideCokernelComparisonRow F g S)]

/-- Actual native local quotient transport retains the original independent image coefficients. -/
theorem wideCokernelComparisonLocalHomologyTransport_coefficient
    (hQ : ∀ i, IsColimit (Q i)) (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X')
    (w : ∀ i, f i ≫ q = p i ≫ g i) :
    ShortComplex.homologyMap (wideCokernelComparisonRowMap (F ⋙ H) f Q g S hQ p q w) ≫
      wideCokernelComparisonLocalHomologyTransport F H g S =
        wideCokernelComparisonLocalHomologyTransport F H f Q ≫
          H.map (ShortComplex.homologyMap (wideCokernelComparisonRowMap F f Q g S hQ p q w)) := by
  unfold wideCokernelComparisonLocalHomologyTransport
  rw [← Category.assoc, ← ShortComplex.homologyMap_comp,
    wideCokernelComparisonRowPostcompose_coefficient_cube, ShortComplex.homologyMap_comp,
    Category.assoc, ShortComplex.mapHomologyIso_hom_naturality, ← Category.assoc]

end Cokernel

end CategoryTheory.Limits.JointEquations
