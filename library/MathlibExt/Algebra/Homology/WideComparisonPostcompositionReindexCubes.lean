/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideKernelComparisonRowPostcomposition
public import MathlibExt.Algebra.Homology.WideCokernelComparisonRowPostcomposition
public import MathlibExt.Algebra.Homology.WideKernelComparisonReindexExactness
public import MathlibExt.Algebra.Homology.WideCokernelComparisonReindexExactness

/-!
# Arbitrary original equation selection commutes with row postcomposition

Native product and coproduct reindex maps commute with the original
postfunctor comparisons. Actual characteristic equations prove the
component cubes for every selection map, including empty or repeated
indices. No surjectivity or preservation assumption is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w w' uC vC uD vD uE vE

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {J : Type w'}
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  (H : D ⥤ E) [Functor.PreservesZeroMorphisms H]
  {X : C} {Y : I → C} (r : J → I)

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasWidePullback X (fun j => (K (r j)).pt) (fun j => (K (r j)).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun j => F.obj (Y (r j)))]
  [HasProduct (fun i => H.obj (F.obj (Y i)))]
  [HasProduct (fun j => H.obj (F.obj (Y (r j))))]

/-- Actual arbitrary kernel equation selection commutes with the original postcomposition map. -/
theorem wideKernelComparisonRowPostcompose_reindex_cube (hK : ∀ i, IsLimit (K i)) :
    H.mapShortComplex.map (wideKernelComparisonRowReindex F f K r hK) ≫
      wideKernelComparisonRowPostcompose F H (fun j => f (r j)) (fun j => K (r j)) =
        wideKernelComparisonRowPostcompose F H f K ≫
          wideKernelComparisonRowReindex (F ⋙ H) f K r hK := by
  apply ShortComplex.hom_ext
  · change H.map (F.map (wideJointKernelReindex f K r hK)) ≫ 𝟙 _ =
      𝟙 _ ≫ H.map (F.map (wideJointKernelReindex f K r hK))
    rw [Category.comp_id, Category.id_comp]
  · change H.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [H.map_id]
  · change H.map (Pi.map' r (fun j => 𝟙 (F.obj (Y (r j))))) ≫
        piComparison H (fun j => F.obj (Y (r j))) =
      piComparison H (fun i => F.obj (Y i)) ≫
        Pi.map' r (fun j => 𝟙 (H.obj (F.obj (Y (r j)))))
    apply Pi.hom_ext
    intro j
    simp only [Category.assoc, piComparison_comp_π, Pi.map'_comp_π,
      piComparison_comp_π_assoc, ← H.map_comp, Category.comp_id]

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasWidePushout X (fun j => (Q (r j)).pt) (fun j => (Q (r j)).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun j => F.obj (Y (r j)))]
  [HasCoproduct (fun i => H.obj (F.obj (Y i)))]
  [HasCoproduct (fun j => H.obj (F.obj (Y (r j))))]

/-- Actual arbitrary image selection commutes with the original quotient-row postcomposition. -/
theorem wideCokernelComparisonRowPostcompose_reindex_cube (hQ : ∀ i, IsColimit (Q i)) :
    wideCokernelComparisonRowReindex (F ⋙ H) f Q r hQ ≫
      wideCokernelComparisonRowPostcompose F H f Q =
        wideCokernelComparisonRowPostcompose F H (fun j => f (r j)) (fun j => Q (r j)) ≫
          H.mapShortComplex.map (wideCokernelComparisonRowReindex F f Q r hQ) := by
  apply ShortComplex.hom_ext
  · change Sigma.map' r (fun j => 𝟙 (H.obj (F.obj (Y (r j))))) ≫
        sigmaComparison H (fun i => F.obj (Y i)) =
      sigmaComparison H (fun j => F.obj (Y (r j))) ≫
        H.map (Sigma.map' r (fun j => 𝟙 (F.obj (Y (r j)))))
    apply Sigma.hom_ext
    intro j
    simp only [← Category.assoc, Sigma.ι_comp_map', ι_comp_sigmaComparison,
      ← H.map_comp, Category.id_comp]
  · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ H.map (𝟙 _)
    rw [H.map_id]
  · change H.map (F.map (wideJointCokernelReindex f Q r hQ)) ≫ 𝟙 _ =
      𝟙 _ ≫ H.map (F.map (wideJointCokernelReindex f Q r hQ))
    rw [Category.comp_id, Category.id_comp]

end Cokernel

end CategoryTheory.Limits.JointEquations
