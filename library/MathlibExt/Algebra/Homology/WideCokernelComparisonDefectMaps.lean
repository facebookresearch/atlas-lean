/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideCokernelComparisonRowMaps
public import MathlibExt.Algebra.Homology.WideCokernelComparisonHomologyDefect

/-!
# Canonical native homology transports actual quotient-comparison defects

Original image coefficient rows act on the actual comparison kernels through
native chosen right homology data. The canonical homology charts retain
the original native homology map. Equal common target coefficients induce
equal defect maps by actual quotient and cycle cancellation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X X' : C} {Y Y' : I → C}
  (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  (g : ∀ i, Y' i ⟶ X') (S : ∀ i, CokernelCofork (g i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasWidePushout X' (fun i => (S i).pt) (fun i => (S i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => F.obj (Y' i))]
  [HasCokernel (Sigma.desc (fun i => F.map (f i)))]
  [HasCokernel (Sigma.desc (fun i => F.map (g i)))]
  [HasKernel (wideJointCokernelComparison F f Q)]
  [HasKernel (wideJointCokernelComparison F g S)]

/-- Original image coefficients act on actual comparison kernels through native right homology. -/
def wideCokernelComparisonDefectMap (hQ : ∀ i, IsColimit (Q i))
    (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X') (w : ∀ i, f i ≫ q = p i ≫ g i) :
    kernel (wideJointCokernelComparison F f Q) ⟶ kernel (wideJointCokernelComparison F g S) :=
  ShortComplex.rightHomologyMap' (wideCokernelComparisonRowMap F f Q g S hQ p q w)
    (ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (wideCokernelComparisonRow F f Q))
    (ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (wideCokernelComparisonRow F g S))

/-- Original identity coefficients induce identity on the actual native quotient defect. -/
theorem wideCokernelComparisonDefectMap_id (hQ : ∀ i, IsColimit (Q i)) :
    wideCokernelComparisonDefectMap F f Q f Q hQ (fun i => 𝟙 (Y i)) (𝟙 X)
      (by intro i; rw [Category.comp_id, Category.id_comp]) = 𝟙 _ := by
  simp only [wideCokernelComparisonDefectMap, wideCokernelComparisonRowMap_id,
    ShortComplex.rightHomologyMap'_id]

/-- Actual quotient-comparison defects depend only on the original mapped common target. -/
theorem wideCokernelComparisonDefectMap_eq_of_common (hQ : ∀ i, IsColimit (Q i))
    (p p' : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X')
    (w : ∀ i, f i ≫ q = p i ≫ g i) (w' : ∀ i, f i ≫ q = p' i ≫ g i) :
    wideCokernelComparisonDefectMap F f Q g S hQ p q w =
      wideCokernelComparisonDefectMap F f Q g S hQ p' q w' := by
  let h₁ := ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
    (wideCokernelComparisonRow F f Q)
  let h₂ := ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
    (wideCokernelComparisonRow F g S)
  let a := wideCokernelComparisonRowMap F f Q g S hQ p q w
  let b := wideCokernelComparisonRowMap F f Q g S hQ p' q w'
  have hc : ShortComplex.opcyclesMap' a h₁ h₂ = ShortComplex.opcyclesMap' b h₁ h₂ :=
    (cancel_epi h₁.p).mp ((ShortComplex.p_opcyclesMap' a h₁ h₂).trans
      (ShortComplex.p_opcyclesMap' b h₁ h₂).symm)
  apply (cancel_mono h₂.ι).mp
  exact (ShortComplex.rightHomologyι_naturality' a h₁ h₂).trans
    ((congrArg (fun c => h₁.ι ≫ c) hc).trans
      (ShortComplex.rightHomologyι_naturality' b h₁ h₂).symm)

section Homology

variable [(wideCokernelComparisonRow F f Q).HasHomology]
  [(wideCokernelComparisonRow F g S).HasHomology]

/-- The actual defect map is the original native row homology map in canonical kernel charts. -/
theorem wideCokernelComparisonDefectMap_homology (hQ : ∀ i, IsColimit (Q i))
    (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X') (w : ∀ i, f i ≫ q = p i ≫ g i) :
    (wideCokernelComparisonRow F f Q).homologyIsoKernelDesc.hom ≫
      wideCokernelComparisonDefectMap F f Q g S hQ p q w =
        ShortComplex.homologyMap (wideCokernelComparisonRowMap F f Q g S hQ p q w) ≫
          (wideCokernelComparisonRow F g S).homologyIsoKernelDesc.hom :=
  ShortComplex.RightHomologyData.rightHomologyIso_hom_naturality
    (wideCokernelComparisonRowMap F f Q g S hQ p q w)
    (ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (wideCokernelComparisonRow F f Q))
    (ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (wideCokernelComparisonRow F g S))

/-- Actual native row homology transport is independent of compatible image-coefficient choices. -/
theorem wideCokernelComparisonHomologyMap_eq_of_common (hQ : ∀ i, IsColimit (Q i))
    (p p' : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X')
    (w : ∀ i, f i ≫ q = p i ≫ g i) (w' : ∀ i, f i ≫ q = p' i ≫ g i) :
    ShortComplex.homologyMap (wideCokernelComparisonRowMap F f Q g S hQ p q w) =
      ShortComplex.homologyMap (wideCokernelComparisonRowMap F f Q g S hQ p' q w') := by
  apply (cancel_mono (wideCokernelComparisonRow F g S).homologyIsoKernelDesc.hom).mp
  exact (wideCokernelComparisonDefectMap_homology F f Q g S hQ p q w).symm.trans
    ((congrArg (fun m => (wideCokernelComparisonRow F f Q).homologyIsoKernelDesc.hom ≫ m)
      (wideCokernelComparisonDefectMap_eq_of_common F f Q g S hQ p p' q w w')).trans
        (wideCokernelComparisonDefectMap_homology F f Q g S hQ p' q w'))

end Homology

end CategoryTheory.Limits.JointEquations

