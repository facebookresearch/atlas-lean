/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideKernelComparisonRowMaps
public import MathlibExt.Algebra.Homology.WideKernelComparisonHomologyDefect

/-!
# Canonical native homology maps transport actual kernel-comparison defects

Original coefficient-row maps act on the actual comparison cokernels through
native left homology data built from chosen kernels and cokernels. The existing
native homology isomorphism identifies these maps with the actual native row
homology map. Equal common coefficients give equal defect maps, by native
cycle and quotient cancellation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X X' : C} {Y Y' : I → C}
  (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  (g : ∀ i, X' ⟶ Y' i) (L : ∀ i, KernelFork (g i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasWidePullback X' (fun i => (L i).pt) (fun i => (L i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => F.obj (Y' i))]
  [HasKernel (Pi.lift (fun i => F.map (f i)))]
  [HasKernel (Pi.lift (fun i => F.map (g i)))]
  [HasCokernel (wideJointKernelComparison F f K)]
  [HasCokernel (wideJointKernelComparison F g L)]

/-- Original coefficients act on actual comparison cokernels through native chosen homology data. -/
def wideKernelComparisonDefectMap (hL : ∀ i, IsLimit (L i))
    (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i) (w : ∀ i, f i ≫ q i = p ≫ g i) :
    cokernel (wideJointKernelComparison F f K) ⟶ cokernel (wideJointKernelComparison F g L) :=
  ShortComplex.leftHomologyMap' (wideKernelComparisonRowMap F f K g L hL p q w)
    (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (wideKernelComparisonRow F f K))
    (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (wideKernelComparisonRow F g L))

/-- Original identity coefficients induce identity on the actual native comparison defect. -/
theorem wideKernelComparisonDefectMap_id (hK : ∀ i, IsLimit (K i)) :
    wideKernelComparisonDefectMap F f K f K hK (𝟙 X) (fun i => 𝟙 (Y i))
      (by intro i; rw [Category.comp_id, Category.id_comp]) = 𝟙 _ := by
  simp only [wideKernelComparisonDefectMap, wideKernelComparisonRowMap_id,
    ShortComplex.leftHomologyMap'_id]

/-- Native actual comparison defects depend only on the original mapped common coefficient. -/
theorem wideKernelComparisonDefectMap_eq_of_common (hL : ∀ i, IsLimit (L i))
    (p : X ⟶ X') (q q' : ∀ i, Y i ⟶ Y' i)
    (w : ∀ i, f i ≫ q i = p ≫ g i) (w' : ∀ i, f i ≫ q' i = p ≫ g i) :
    wideKernelComparisonDefectMap F f K g L hL p q w =
      wideKernelComparisonDefectMap F f K g L hL p q' w' := by
  let h₁ := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
    (wideKernelComparisonRow F f K)
  let h₂ := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
    (wideKernelComparisonRow F g L)
  let a := wideKernelComparisonRowMap F f K g L hL p q w
  let b := wideKernelComparisonRowMap F f K g L hL p q' w'
  have hc : ShortComplex.cyclesMap' a h₁ h₂ = ShortComplex.cyclesMap' b h₁ h₂ :=
    (cancel_mono h₂.i).mp ((ShortComplex.cyclesMap'_i a h₁ h₂).trans
      (ShortComplex.cyclesMap'_i b h₁ h₂).symm)
  apply (cancel_epi h₁.π).mp
  exact (ShortComplex.leftHomologyπ_naturality' a h₁ h₂).trans
    ((congrArg (fun c => c ≫ h₂.π) hc).trans
      (ShortComplex.leftHomologyπ_naturality' b h₁ h₂).symm)

section Homology

variable [(wideKernelComparisonRow F f K).HasHomology]
  [(wideKernelComparisonRow F g L).HasHomology]

/-- The canonical actual defect map is the original native homology map in the native charts. -/
theorem wideKernelComparisonDefectMap_homology (hL : ∀ i, IsLimit (L i))
    (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i) (w : ∀ i, f i ≫ q i = p ≫ g i) :
    (wideKernelComparisonRow F f K).homologyIsoCokernelLift.hom ≫
      wideKernelComparisonDefectMap F f K g L hL p q w =
        ShortComplex.homologyMap (wideKernelComparisonRowMap F f K g L hL p q w) ≫
          (wideKernelComparisonRow F g L).homologyIsoCokernelLift.hom :=
  ShortComplex.LeftHomologyData.leftHomologyIso_hom_naturality
    (wideKernelComparisonRowMap F f K g L hL p q w)
    (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (wideKernelComparisonRow F f K))
    (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (wideKernelComparisonRow F g L))

/-- Actual native row homology transport is independent of compatible target coefficient choices. -/
theorem wideKernelComparisonHomologyMap_eq_of_common (hL : ∀ i, IsLimit (L i))
    (p : X ⟶ X') (q q' : ∀ i, Y i ⟶ Y' i)
    (w : ∀ i, f i ≫ q i = p ≫ g i) (w' : ∀ i, f i ≫ q' i = p ≫ g i) :
    ShortComplex.homologyMap (wideKernelComparisonRowMap F f K g L hL p q w) =
      ShortComplex.homologyMap (wideKernelComparisonRowMap F f K g L hL p q' w') := by
  apply (cancel_mono (wideKernelComparisonRow F g L).homologyIsoCokernelLift.hom).mp
  exact (wideKernelComparisonDefectMap_homology F f K g L hL p q w).symm.trans
    ((congrArg (fun m => (wideKernelComparisonRow F f K).homologyIsoCokernelLift.hom ≫ m)
      (wideKernelComparisonDefectMap_eq_of_common F f K g L hL p q q' w w')).trans
        (wideKernelComparisonDefectMap_homology F f K g L hL p q' w'))

end Homology

end CategoryTheory.Limits.JointEquations

