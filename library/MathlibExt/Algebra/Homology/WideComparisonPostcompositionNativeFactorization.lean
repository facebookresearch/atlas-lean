/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideKernelComparisonRowPostcomposition
public import MathlibExt.Algebra.Homology.WideCokernelComparisonRowPostcomposition

/-!
# Original composite comparisons factor through native kernel and cokernel comparisons

The comparison for a composite functor uses the original first comparison,
the native kernel or cokernel comparison for the postfunctor, and the
native product or coproduct row map. Their characteristic equations earn
the exact factorization without any preservation assumption.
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
  [HasKernel (Pi.lift (fun i => F.map (f i)))]
  [HasKernel (H.map (Pi.lift (fun i => F.map (f i))))]
  [HasKernel (Pi.lift (fun i => H.map (F.map (f i))))]

/-- Actual composite kernel comparison factors through the two original native comparisons. -/
theorem wideJointKernelComparison_postcompose_factorization :
    H.map (wideJointKernelComparison F f K) ≫
      kernelComparison (Pi.lift (fun i => F.map (f i))) H ≫
        kernel.map (H.map (Pi.lift (fun i => F.map (f i))))
          (Pi.lift (fun i => H.map (F.map (f i)))) (𝟙 _)
          (piComparison H (fun i => F.obj (Y i)))
          (by
            rw [Category.id_comp]
            exact map_lift_piComparison H (fun i => F.obj (Y i))
              (F.obj X) (fun i => F.map (f i))) =
      wideJointKernelComparison (F ⋙ H) f K := by
  apply (cancel_mono (kernel.ι (Pi.lift (fun i => H.map (F.map (f i)))))).mp
  simp only [Category.assoc, kernel.map, kernel.lift_ι, Category.comp_id,
    kernelComparison_comp_ι, ← H.map_comp, wideJointKernelComparison_ι, Functor.comp_map]

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => H.obj (F.obj (Y i)))]
  [HasCokernel (Sigma.desc (fun i => F.map (f i)))]
  [HasCokernel (H.map (Sigma.desc (fun i => F.map (f i))))]
  [HasCokernel (Sigma.desc (fun i => H.map (F.map (f i))))]

/-- The actual composite quotient comparison retains the native coproduct and cokernel maps. -/
theorem wideJointCokernelComparison_postcompose_factorization :
    cokernel.map (Sigma.desc (fun i => H.map (F.map (f i))))
      (H.map (Sigma.desc (fun i => F.map (f i))))
      (sigmaComparison H (fun i => F.obj (Y i))) (𝟙 _)
      (by
        rw [Category.comp_id]
        exact (sigmaComparison_map_desc H (fun i => F.obj (Y i))
          (F.obj X) (fun i => F.map (f i))).symm) ≫
      cokernelComparison (Sigma.desc (fun i => F.map (f i))) H ≫
        H.map (wideJointCokernelComparison F f Q) =
          wideJointCokernelComparison (F ⋙ H) f Q := by
  apply (cancel_epi (cokernel.π (Sigma.desc (fun i => H.map (F.map (f i)))))).mp
  simp only [← Category.assoc, cokernel.map, cokernel.π_desc, Category.id_comp,
    π_comp_cokernelComparison, ← H.map_comp, wideJointCokernelπ_comparison, Functor.comp_map]

end Cokernel

end CategoryTheory.Limits.JointEquations
