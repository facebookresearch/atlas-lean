/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideKernelComparisonDefectMaps
public import MathlibExt.Algebra.Homology.WideCokernelComparisonDefectMaps

/-!
# Actual finite-family defect maps retain original coefficient composition

Canonical native left and right homology maps compose along the actual
original comparison-row maps. Their original coefficient formulas therefore
give composition on comparison cokernels and kernels, without a second
homology or quotient-map factory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X X' X'' : C} {Y Y' Y'' : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  (g : ∀ i, X' ⟶ Y' i) (L : ∀ i, KernelFork (g i))
  (h : ∀ i, X'' ⟶ Y'' i) (M : ∀ i, KernelFork (h i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasWidePullback X' (fun i => (L i).pt) (fun i => (L i).ι)]
  [HasWidePullback X'' (fun i => (M i).pt) (fun i => (M i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => F.obj (Y' i))]
  [HasProduct (fun i => F.obj (Y'' i))]
  [HasKernel (Pi.lift (fun i => F.map (f i)))]
  [HasKernel (Pi.lift (fun i => F.map (g i)))]
  [HasKernel (Pi.lift (fun i => F.map (h i)))]
  [HasCokernel (wideJointKernelComparison F f K)]
  [HasCokernel (wideJointKernelComparison F g L)]
  [HasCokernel (wideJointKernelComparison F h M)]

/-- Actual original mapped coefficient composition gives native comparison-defect composition. -/
theorem wideKernelComparisonDefectMap_comp
    (hL : ∀ i, IsLimit (L i)) (hM : ∀ i, IsLimit (M i))
    (p : X ⟶ X') (p' : X' ⟶ X'') (q : ∀ i, Y i ⟶ Y' i)
    (q' : ∀ i, Y' i ⟶ Y'' i) (w : ∀ i, f i ≫ q i = p ≫ g i)
    (w' : ∀ i, g i ≫ q' i = p' ≫ h i) :
    wideKernelComparisonDefectMap F f K g L hL p q w ≫
      wideKernelComparisonDefectMap F g L h M hM p' q' w' =
        wideKernelComparisonDefectMap F f K h M hM (p ≫ p') (fun i => q i ≫ q' i)
          (by intro i; rw [← Category.assoc, w i, Category.assoc, w' i, ← Category.assoc]) := by
  unfold wideKernelComparisonDefectMap
  rw [← ShortComplex.leftHomologyMap'_comp, wideKernelComparisonRowMap_comp]

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  (g : ∀ i, Y' i ⟶ X') (S : ∀ i, CokernelCofork (g i))
  (h : ∀ i, Y'' i ⟶ X'') (T : ∀ i, CokernelCofork (h i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasWidePushout X' (fun i => (S i).pt) (fun i => (S i).π)]
  [HasWidePushout X'' (fun i => (T i).pt) (fun i => (T i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => F.obj (Y' i))]
  [HasCoproduct (fun i => F.obj (Y'' i))]
  [HasCokernel (Sigma.desc (fun i => F.map (f i)))]
  [HasCokernel (Sigma.desc (fun i => F.map (g i)))]
  [HasCokernel (Sigma.desc (fun i => F.map (h i)))]
  [HasKernel (wideJointCokernelComparison F f Q)]
  [HasKernel (wideJointCokernelComparison F g S)]
  [HasKernel (wideJointCokernelComparison F h T)]

/-- Actual original image coefficient composition gives native quotient-defect composition. -/
theorem wideCokernelComparisonDefectMap_comp
    (hQ : ∀ i, IsColimit (Q i)) (hS : ∀ i, IsColimit (S i))
    (p : ∀ i, Y i ⟶ Y' i) (p' : ∀ i, Y' i ⟶ Y'' i) (q : X ⟶ X') (q' : X' ⟶ X'')
    (w : ∀ i, f i ≫ q = p i ≫ g i) (w' : ∀ i, g i ≫ q' = p' i ≫ h i) :
    wideCokernelComparisonDefectMap F f Q g S hQ p q w ≫
      wideCokernelComparisonDefectMap F g S h T hS p' q' w' =
        wideCokernelComparisonDefectMap F f Q h T hQ (fun i => p i ≫ p' i) (q ≫ q')
          (by intro i; rw [← Category.assoc, w i, Category.assoc, w' i, ← Category.assoc]) := by
  unfold wideCokernelComparisonDefectMap
  rw [← ShortComplex.rightHomologyMap'_comp, wideCokernelComparisonRowMap_comp]

end Cokernel

end CategoryTheory.Limits.JointEquations

