/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideKernelComparisonDefectTransformations
public import MathlibExt.Algebra.Homology.WideCokernelComparisonDefectTransformations

/-!
# Original comparison classes retain actual natural-transformation components

The original product-kernel class descends through the actual obstruction
projection and native row homology. Dually, the original coproduct-cokernel
cycle inclusion retains the actual quotient map. Native chosen homology
data proves both equations from the original natural components alone.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F G : C ⥤ D) [Functor.PreservesZeroMorphisms F] [Functor.PreservesZeroMorphisms G]
  {X : C} {Y : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => G.obj (Y i))]
  [HasKernel (Pi.lift (fun i => F.map (f i)))]
  [HasKernel (Pi.lift (fun i => G.map (f i)))]
  [HasCokernel (wideJointKernelComparison F f K)]
  [HasCokernel (wideJointKernelComparison G f K)]
  [(wideKernelComparisonRow F f K).HasHomology]
  [(wideKernelComparisonRow G f K).HasHomology]

/-- Original product-kernel classes retain their actual natural-component homology transport. -/
theorem wideKernelComparisonObstruction_transformation (a : F ⟶ G) :
    kernel.map (Pi.lift (fun i => F.map (f i))) (Pi.lift (fun i => G.map (f i)))
      (a.app X) (Pi.map (fun i => a.app (Y i)))
      (wideKernelComparisonRowTransformation F G f K a).comm₂₃.symm ≫
        wideKernelComparisonObstruction G f K =
          wideKernelComparisonObstruction F f K ≫
            ShortComplex.homologyMap (wideKernelComparisonRowTransformation F G f K a) := by
  let h₁ := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
    (wideKernelComparisonRow F f K)
  let h₂ := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
    (wideKernelComparisonRow G f K)
  let b := wideKernelComparisonRowTransformation F G f K a
  have hc : ShortComplex.cyclesMap' b h₁ h₂ =
      kernel.map (Pi.lift (fun i => F.map (f i))) (Pi.lift (fun i => G.map (f i)))
        (a.app X) (Pi.map (fun i => a.app (Y i))) b.comm₂₃.symm := by
    apply (cancel_mono h₂.i).mp
    change ShortComplex.cyclesMap' b h₁ h₂ ≫ h₂.i =
      kernel.map _ _ _ _ _ ≫ kernel.ι (Pi.lift (fun i => G.map (f i)))
    rw [kernel.map, kernel.lift_ι]
    exact ShortComplex.cyclesMap'_i b h₁ h₂
  change kernel.map _ _ _ _ _ ≫ (h₂.π ≫ h₂.homologyIso.inv) =
    (h₁.π ≫ h₁.homologyIso.inv) ≫ ShortComplex.homologyMap b
  rw [← hc, ← Category.assoc, ← ShortComplex.leftHomologyπ_naturality', Category.assoc,
    ← ShortComplex.LeftHomologyData.leftHomologyIso_inv_naturality, ← Category.assoc]

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => G.obj (Y i))]
  [HasCokernel (Sigma.desc (fun i => F.map (f i)))]
  [HasCokernel (Sigma.desc (fun i => G.map (f i)))]
  [HasKernel (wideJointCokernelComparison F f Q)]
  [HasKernel (wideJointCokernelComparison G f Q)]
  [(wideCokernelComparisonRow F f Q).HasHomology]
  [(wideCokernelComparisonRow G f Q).HasHomology]

/-- Original quotient cycles retain the actual natural-component quotient map on homology. -/
theorem wideCokernelComparisonCycle_transformation (a : F ⟶ G) :
    ShortComplex.homologyMap (wideCokernelComparisonRowTransformation F G f Q a) ≫
      wideCokernelComparisonCycle G f Q =
        wideCokernelComparisonCycle F f Q ≫
          cokernel.map (Sigma.desc (fun i => F.map (f i)))
            (Sigma.desc (fun i => G.map (f i)))
            (Sigma.map (fun i => a.app (Y i))) (a.app X)
            (wideCokernelComparisonRowTransformation F G f Q a).comm₁₂.symm := by
  let h₁ := ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
    (wideCokernelComparisonRow F f Q)
  let h₂ := ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
    (wideCokernelComparisonRow G f Q)
  let b := wideCokernelComparisonRowTransformation F G f Q a
  have hc : ShortComplex.opcyclesMap' b h₁ h₂ =
      cokernel.map (Sigma.desc (fun i => F.map (f i)))
        (Sigma.desc (fun i => G.map (f i)))
        (Sigma.map (fun i => a.app (Y i))) (a.app X) b.comm₁₂.symm := by
    apply (cancel_epi h₁.p).mp
    change h₁.p ≫ ShortComplex.opcyclesMap' b h₁ h₂ =
      cokernel.π (Sigma.desc (fun i => F.map (f i))) ≫ cokernel.map _ _ _ _ _
    rw [cokernel.map, cokernel.π_desc]
    exact ShortComplex.p_opcyclesMap' b h₁ h₂
  change ShortComplex.homologyMap b ≫ (h₂.homologyIso.hom ≫ h₂.ι) =
    (h₁.homologyIso.hom ≫ h₁.ι) ≫ cokernel.map _ _ _ _ _
  rw [← hc, ← Category.assoc,
    ← ShortComplex.RightHomologyData.rightHomologyIso_hom_naturality, Category.assoc,
    ShortComplex.rightHomologyι_naturality', ← Category.assoc]

end Cokernel

end CategoryTheory.Limits.JointEquations
