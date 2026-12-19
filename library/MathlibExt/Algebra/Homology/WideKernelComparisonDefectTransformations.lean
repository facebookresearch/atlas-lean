/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideKernelComparisonRowTransformations
public import MathlibExt.Algebra.Homology.WideKernelComparisonHomologyDefect

/-!
# Original natural components transport the actual wide-kernel comparison defects

Native chosen left homology data sends the original row transformation
to a map between actual comparison cokernels. Identity, composition and
dependence on the common-source component follow through native cycle
and quotient maps. The existing homology chart retains that same map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F G : C ⥤ D) [Functor.PreservesZeroMorphisms F] [Functor.PreservesZeroMorphisms G]
  {X : C} {Y : I → C} (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => G.obj (Y i))]
  [HasKernel (Pi.lift (fun i => F.map (f i)))]
  [HasKernel (Pi.lift (fun i => G.map (f i)))]
  [HasCokernel (wideJointKernelComparison F f K)]
  [HasCokernel (wideJointKernelComparison G f K)]

/-- Actual natural components act on the original comparison cokernel through native homology. -/
def wideKernelComparisonDefectTransformation (a : F ⟶ G) :
    cokernel (wideJointKernelComparison F f K) ⟶
      cokernel (wideJointKernelComparison G f K) :=
  ShortComplex.leftHomologyMap' (wideKernelComparisonRowTransformation F G f K a)
    (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (wideKernelComparisonRow F f K))
    (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (wideKernelComparisonRow G f K))

/-- The actual identity natural component gives identity on the original comparison defect. -/
theorem wideKernelComparisonDefectTransformation_id :
    wideKernelComparisonDefectTransformation F F f K (𝟙 F) = 𝟙 _ := by
  simp only [wideKernelComparisonDefectTransformation, wideKernelComparisonRowTransformation_id,
    ShortComplex.leftHomologyMap'_id]

/-- Equal original common-source components induce equal actual comparison-defect maps. -/
theorem wideKernelComparisonDefectTransformation_eq_of_common
    (a b : F ⟶ G) (h : a.app X = b.app X) :
    wideKernelComparisonDefectTransformation F G f K a =
      wideKernelComparisonDefectTransformation F G f K b := by
  let h₁ := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
    (wideKernelComparisonRow F f K)
  let h₂ := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
    (wideKernelComparisonRow G f K)
  let a' := wideKernelComparisonRowTransformation F G f K a
  let b' := wideKernelComparisonRowTransformation F G f K b
  have hc : ShortComplex.cyclesMap' a' h₁ h₂ = ShortComplex.cyclesMap' b' h₁ h₂ := by
    apply (cancel_mono h₂.i).mp
    exact (ShortComplex.cyclesMap'_i a' h₁ h₂).trans
      ((congrArg (fun m => h₁.i ≫ m) h).trans
        (ShortComplex.cyclesMap'_i b' h₁ h₂).symm)
  apply (cancel_epi h₁.π).mp
  exact (ShortComplex.leftHomologyπ_naturality' a' h₁ h₂).trans
    ((congrArg (fun m => m ≫ h₂.π) hc).trans
      (ShortComplex.leftHomologyπ_naturality' b' h₁ h₂).symm)

section Composition

variable (H : C ⥤ D) [Functor.PreservesZeroMorphisms H]
  [HasProduct (fun i => H.obj (Y i))]
  [HasKernel (Pi.lift (fun i => H.map (f i)))]
  [HasCokernel (wideJointKernelComparison H f K)]

/-- Original natural-transformation composition is retained by actual kernel-defect transport. -/
theorem wideKernelComparisonDefectTransformation_comp (a : F ⟶ G) (b : G ⟶ H) :
    wideKernelComparisonDefectTransformation F G f K a ≫
      wideKernelComparisonDefectTransformation G H f K b =
        wideKernelComparisonDefectTransformation F H f K (a ≫ b) := by
  simp only [wideKernelComparisonDefectTransformation,
    ← ShortComplex.leftHomologyMap'_comp, wideKernelComparisonRowTransformation_comp]

end Composition

section Homology

variable [(wideKernelComparisonRow F f K).HasHomology]
  [(wideKernelComparisonRow G f K).HasHomology]

/-- The existing native cokernel chart identifies the original natural defect map. -/
theorem wideKernelComparisonDefectTransformation_homology (a : F ⟶ G) :
    (wideKernelComparisonRow F f K).homologyIsoCokernelLift.hom ≫
      wideKernelComparisonDefectTransformation F G f K a =
        ShortComplex.homologyMap (wideKernelComparisonRowTransformation F G f K a) ≫
          (wideKernelComparisonRow G f K).homologyIsoCokernelLift.hom :=
  ShortComplex.LeftHomologyData.leftHomologyIso_hom_naturality
    (wideKernelComparisonRowTransformation F G f K a)
    (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (wideKernelComparisonRow F f K))
    (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (wideKernelComparisonRow G f K))

end Homology

end CategoryTheory.Limits.JointEquations
