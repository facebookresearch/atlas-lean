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
# Identity and composition retain original postcomposition row maps

The native product and coproduct comparisons retain identity functors
and two successive postfunctors. Their characteristic equations prove
the equalities on original row components. No product or coproduct
preservation hypothesis, or chosen coherence isomorphism, is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD uE vE uT vT

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  {T : Type uT} [Category.{vT} T] [HasZeroMorphisms T]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X : C} {Y : I → C}

section KernelIdentity

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))]

/-- The actual kernel-row postcomposition with identity retains the original identity row map. -/
theorem wideKernelComparisonRowPostcompose_id :
    wideKernelComparisonRowPostcompose F (𝟭 D) f K = 𝟙 _ := by
  apply ShortComplex.hom_ext
  · rfl
  · rfl
  · change piComparison (𝟭 D) (fun i => F.obj (Y i)) = 𝟙 _
    apply Pi.hom_ext
    intro i
    simp only [piComparison_comp_π, Functor.id_map, Category.id_comp]

end KernelIdentity

section CokernelIdentity

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))]

/-- Identity postcomposition retains the original actual quotient-row identity map. -/
theorem wideCokernelComparisonRowPostcompose_id :
    wideCokernelComparisonRowPostcompose F (𝟭 D) f Q = 𝟙 _ := by
  apply ShortComplex.hom_ext
  · change sigmaComparison (𝟭 D) (fun i => F.obj (Y i)) = 𝟙 _
    apply Sigma.hom_ext
    intro i
    simp only [ι_comp_sigmaComparison, Functor.id_map, Category.comp_id]
  · rfl
  · rfl

end CokernelIdentity

variable (H : D ⥤ E) [Functor.PreservesZeroMorphisms H]
  (J : E ⥤ T) [Functor.PreservesZeroMorphisms J]

section KernelComposition

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => H.obj (F.obj (Y i)))]
  [HasProduct (fun i => J.obj (H.obj (F.obj (Y i))))]

/-- Two actual original kernel-row postcomposition maps equal the map of the composite functor. -/
theorem wideKernelComparisonRowPostcompose_comp :
    J.mapShortComplex.map (wideKernelComparisonRowPostcompose F H f K) ≫
      wideKernelComparisonRowPostcompose (F ⋙ H) J f K =
        wideKernelComparisonRowPostcompose F (H ⋙ J) f K := by
  apply ShortComplex.hom_ext
  · change J.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _
    rw [J.map_id, Category.id_comp]
  · change J.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _
    rw [J.map_id, Category.id_comp]
  · change J.map (piComparison H (fun i => F.obj (Y i))) ≫
        piComparison J (fun i => H.obj (F.obj (Y i))) =
      piComparison (H ⋙ J) (fun i => F.obj (Y i))
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, piComparison_comp_π, ← J.map_comp, Functor.comp_map]

end KernelComposition

section CokernelComposition

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => H.obj (F.obj (Y i)))]
  [HasCoproduct (fun i => J.obj (H.obj (F.obj (Y i))))]

/-- Actual successive quotient-row postcomposition retains the composite functor comparison. -/
theorem wideCokernelComparisonRowPostcompose_comp :
    wideCokernelComparisonRowPostcompose (F ⋙ H) J f Q ≫
      J.mapShortComplex.map (wideCokernelComparisonRowPostcompose F H f Q) =
        wideCokernelComparisonRowPostcompose F (H ⋙ J) f Q := by
  apply ShortComplex.hom_ext
  · change sigmaComparison J (fun i => H.obj (F.obj (Y i))) ≫
        J.map (sigmaComparison H (fun i => F.obj (Y i))) =
      sigmaComparison (H ⋙ J) (fun i => F.obj (Y i))
    apply Sigma.hom_ext
    intro i
    simp only [← Category.assoc, ι_comp_sigmaComparison, ← J.map_comp, Functor.comp_map]
  · change 𝟙 _ ≫ J.map (𝟙 _) = 𝟙 _
    rw [J.map_id, Category.id_comp]
  · change 𝟙 _ ≫ J.map (𝟙 _) = 𝟙 _
    rw [J.map_id, Category.id_comp]

end CokernelComposition

end CategoryTheory.Limits.JointEquations
