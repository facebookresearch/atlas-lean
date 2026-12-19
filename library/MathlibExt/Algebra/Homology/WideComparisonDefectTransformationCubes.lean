/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideComparisonCoefficientTransformationCubes
public import MathlibExt.Algebra.Homology.WideKernelComparisonDefectTransformations
public import MathlibExt.Algebra.Homology.WideCokernelComparisonDefectTransformations
public import MathlibExt.Algebra.Homology.WideKernelComparisonDefectMaps
public import MathlibExt.Algebra.Homology.WideCokernelComparisonDefectMaps

/-!
# Actual original coefficient cubes descend through the native defect models

The earned row cube induces a cube between the actual comparison
cokernels and kernels. Native left and right homology composition applies
to the original chosen models along both paths. No global homology choice,
exactness assumption or supplied defect compatibility square is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F G : C ⥤ D) [Functor.PreservesZeroMorphisms F] [Functor.PreservesZeroMorphisms G]
  {X X' : C} {Y Y' : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  (g : ∀ i, X' ⟶ Y' i) (L : ∀ i, KernelFork (g i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasWidePullback X' (fun i => (L i).pt) (fun i => (L i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => F.obj (Y' i))]
  [HasProduct (fun i => G.obj (Y i))] [HasProduct (fun i => G.obj (Y' i))]
  [HasKernel (Pi.lift (fun i => F.map (f i)))]
  [HasKernel (Pi.lift (fun i => F.map (g i)))]
  [HasKernel (Pi.lift (fun i => G.map (f i)))]
  [HasKernel (Pi.lift (fun i => G.map (g i)))]
  [HasCokernel (wideJointKernelComparison F f K)]
  [HasCokernel (wideJointKernelComparison F g L)]
  [HasCokernel (wideJointKernelComparison G f K)]
  [HasCokernel (wideJointKernelComparison G g L)]

/-- Original coefficient and natural-component paths agree on actual kernel comparison defects. -/
theorem wideKernelComparisonDefect_coefficient_cube (a : F ⟶ G)
    (hL : ∀ i, IsLimit (L i)) (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i)
    (w : ∀ i, f i ≫ q i = p ≫ g i) :
    wideKernelComparisonDefectMap F f K g L hL p q w ≫
      wideKernelComparisonDefectTransformation F G g L a =
        wideKernelComparisonDefectTransformation F G f K a ≫
          wideKernelComparisonDefectMap G f K g L hL p q w := by
  let h₁ := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
    (wideKernelComparisonRow F f K)
  let h₂ := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
    (wideKernelComparisonRow F g L)
  let h₃ := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
    (wideKernelComparisonRow G f K)
  let h₄ := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
    (wideKernelComparisonRow G g L)
  let a₁ := wideKernelComparisonRowMap F f K g L hL p q w
  let a₂ := wideKernelComparisonRowTransformation F G g L a
  let b₁ := wideKernelComparisonRowTransformation F G f K a
  let b₂ := wideKernelComparisonRowMap G f K g L hL p q w
  change ShortComplex.leftHomologyMap' a₁ h₁ h₂ ≫
      ShortComplex.leftHomologyMap' a₂ h₂ h₄ =
    ShortComplex.leftHomologyMap' b₁ h₁ h₃ ≫ ShortComplex.leftHomologyMap' b₂ h₃ h₄
  rw [← ShortComplex.leftHomologyMap'_comp a₁ a₂ h₁ h₂ h₄,
    ← ShortComplex.leftHomologyMap'_comp b₁ b₂ h₁ h₃ h₄]
  exact congrArg (fun m => ShortComplex.leftHomologyMap' m h₁ h₄)
    (wideKernelComparisonRow_coefficient_cube F G f K g L a hL p q w)

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  (g : ∀ i, Y' i ⟶ X') (S : ∀ i, CokernelCofork (g i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasWidePushout X' (fun i => (S i).pt) (fun i => (S i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => F.obj (Y' i))]
  [HasCoproduct (fun i => G.obj (Y i))] [HasCoproduct (fun i => G.obj (Y' i))]
  [HasCokernel (Sigma.desc (fun i => F.map (f i)))]
  [HasCokernel (Sigma.desc (fun i => F.map (g i)))]
  [HasCokernel (Sigma.desc (fun i => G.map (f i)))]
  [HasCokernel (Sigma.desc (fun i => G.map (g i)))]
  [HasKernel (wideJointCokernelComparison F f Q)]
  [HasKernel (wideJointCokernelComparison F g S)]
  [HasKernel (wideJointCokernelComparison G f Q)]
  [HasKernel (wideJointCokernelComparison G g S)]

/-- Original image coefficient and natural-component paths agree on actual quotient defects. -/
theorem wideCokernelComparisonDefect_coefficient_cube (a : F ⟶ G)
    (hQ : ∀ i, IsColimit (Q i)) (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X')
    (w : ∀ i, f i ≫ q = p i ≫ g i) :
    wideCokernelComparisonDefectMap F f Q g S hQ p q w ≫
      wideCokernelComparisonDefectTransformation F G g S a =
        wideCokernelComparisonDefectTransformation F G f Q a ≫
          wideCokernelComparisonDefectMap G f Q g S hQ p q w := by
  let h₁ := ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
    (wideCokernelComparisonRow F f Q)
  let h₂ := ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
    (wideCokernelComparisonRow F g S)
  let h₃ := ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
    (wideCokernelComparisonRow G f Q)
  let h₄ := ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
    (wideCokernelComparisonRow G g S)
  let a₁ := wideCokernelComparisonRowMap F f Q g S hQ p q w
  let a₂ := wideCokernelComparisonRowTransformation F G g S a
  let b₁ := wideCokernelComparisonRowTransformation F G f Q a
  let b₂ := wideCokernelComparisonRowMap G f Q g S hQ p q w
  change ShortComplex.rightHomologyMap' a₁ h₁ h₂ ≫
      ShortComplex.rightHomologyMap' a₂ h₂ h₄ =
    ShortComplex.rightHomologyMap' b₁ h₁ h₃ ≫ ShortComplex.rightHomologyMap' b₂ h₃ h₄
  rw [← ShortComplex.rightHomologyMap'_comp a₁ a₂ h₁ h₂ h₄,
    ← ShortComplex.rightHomologyMap'_comp b₁ b₂ h₁ h₃ h₄]
  exact congrArg (fun m => ShortComplex.rightHomologyMap' m h₁ h₄)
    (wideCokernelComparisonRow_coefficient_cube F G f Q g S a hQ p q w)

end Cokernel

end CategoryTheory.Limits.JointEquations
