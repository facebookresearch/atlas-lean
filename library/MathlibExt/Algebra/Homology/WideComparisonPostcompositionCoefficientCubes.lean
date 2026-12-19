/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideKernelComparisonRowPostcomposition
public import MathlibExt.Algebra.Homology.WideCokernelComparisonRowPostcomposition
public import MathlibExt.Algebra.Homology.WideKernelComparisonRowMaps
public import MathlibExt.Algebra.Homology.WideCokernelComparisonRowMaps

/-!
# Actual original coefficient maps commute with comparison-row postcomposition

Map an original coefficient row under a second functor, then use the
native product or coproduct comparison. The result equals the original
row coefficient of the composite functor along the other path. The
component proof uses the actual native comparison characteristic and
the original coefficient maps; no supplied cube or local preservation premise is needed.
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
  (g : ∀ i, X' ⟶ Y' i) (L : ∀ i, KernelFork (g i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasWidePullback X' (fun i => (L i).pt) (fun i => (L i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => F.obj (Y' i))]
  [HasProduct (fun i => H.obj (F.obj (Y i)))]
  [HasProduct (fun i => H.obj (F.obj (Y' i)))]

/-- Original independent kernel coefficients commute with the actual postcomposition row map. -/
theorem wideKernelComparisonRowPostcompose_coefficient_cube
    (hL : ∀ i, IsLimit (L i)) (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i)
    (w : ∀ i, f i ≫ q i = p ≫ g i) :
    H.mapShortComplex.map (wideKernelComparisonRowMap F f K g L hL p q w) ≫
      wideKernelComparisonRowPostcompose F H g L =
        wideKernelComparisonRowPostcompose F H f K ≫
          wideKernelComparisonRowMap (F ⋙ H) f K g L hL p q w := by
  apply ShortComplex.hom_ext
  · change H.map (F.map (wideJointKernelMap f K g L hL p q w)) ≫ 𝟙 _ =
      𝟙 _ ≫ H.map (F.map (wideJointKernelMap f K g L hL p q w))
    rw [Category.comp_id, Category.id_comp]
  · change H.map (F.map p) ≫ 𝟙 _ = 𝟙 _ ≫ H.map (F.map p)
    rw [Category.comp_id, Category.id_comp]
  · change H.map (Pi.map (fun i => F.map (q i))) ≫
        piComparison H (fun i => F.obj (Y' i)) =
      piComparison H (fun i => F.obj (Y i)) ≫ Pi.map (fun i => H.map (F.map (q i)))
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, piComparison_comp_π, Pi.map_π,
      piComparison_comp_π_assoc, ← H.map_comp]

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  (g : ∀ i, Y' i ⟶ X') (S : ∀ i, CokernelCofork (g i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasWidePushout X' (fun i => (S i).pt) (fun i => (S i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => F.obj (Y' i))]
  [HasCoproduct (fun i => H.obj (F.obj (Y i)))]
  [HasCoproduct (fun i => H.obj (F.obj (Y' i)))]

/-- Original independent image coefficients commute with actual quotient-row postcomposition. -/
theorem wideCokernelComparisonRowPostcompose_coefficient_cube
    (hQ : ∀ i, IsColimit (Q i)) (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X')
    (w : ∀ i, f i ≫ q = p i ≫ g i) :
    wideCokernelComparisonRowMap (F ⋙ H) f Q g S hQ p q w ≫
      wideCokernelComparisonRowPostcompose F H g S =
        wideCokernelComparisonRowPostcompose F H f Q ≫
          H.mapShortComplex.map (wideCokernelComparisonRowMap F f Q g S hQ p q w) := by
  apply ShortComplex.hom_ext
  · change Sigma.map (fun i => H.map (F.map (p i))) ≫
        sigmaComparison H (fun i => F.obj (Y' i)) =
      sigmaComparison H (fun i => F.obj (Y i)) ≫ H.map (Sigma.map (fun i => F.map (p i)))
    apply Sigma.hom_ext
    intro i
    simp only [← Category.assoc, Sigma.ι_map, ι_comp_sigmaComparison,
      ι_comp_sigmaComparison_assoc, ← H.map_comp]
  · change H.map (F.map q) ≫ 𝟙 _ = 𝟙 _ ≫ H.map (F.map q)
    rw [Category.comp_id, Category.id_comp]
  · change H.map (F.map (wideJointCokernelMap f Q g S hQ p q w)) ≫ 𝟙 _ =
      𝟙 _ ≫ H.map (F.map (wideJointCokernelMap f Q g S hQ p q w))
    rw [Category.comp_id, Category.id_comp]

end Cokernel

end CategoryTheory.Limits.JointEquations
