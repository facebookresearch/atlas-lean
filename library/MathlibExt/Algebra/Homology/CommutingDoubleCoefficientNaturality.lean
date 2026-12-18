/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CommutingDoubleCoefficientComparison

/-!
# Two-variable naturality of actual double-operator coefficient comparisons

The original coefficient map can change both commuting operators, while
the category coefficient functor changes their ambient category. These
two operations commute on the actual universal maps. Natural transformations
between coefficient functors earn their two operator squares from ordinary
naturality, so no comparison square is an extra premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.Limits.CommutingOperators

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasKernels D] [HasCokernels D]
  (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  {X Y : C}

/-- Original operator-coefficient maps commute with the actual kernel comparison. -/
theorem doubleKernelComparison_naturality
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    F.map (doubleKernelMap b c h b' c' h' u hb hc) ≫
        doubleKernelComparison F b' c' h' =
      doubleKernelComparison F b c h ≫
        doubleKernelMap (F.map b) (F.map c) (mapOperatorCommutes F b c h)
          (F.map b') (F.map c') (mapOperatorCommutes F b' c' h') (F.map u)
          (mapOperatorSquare F b b' u hb) (mapOperatorSquare F c c' u hc) := by
  apply doubleKernel_hom_ext _ _ _
  simp only [Category.assoc, doubleKernelComparison_ι, doubleKernelMap_ι,
    doubleKernelComparison_ι_assoc, ← F.map_comp, doubleKernelMap_ι]

/-- Original operator-coefficient maps commute with the actual cokernel comparison. -/
theorem doubleCokernelComparison_naturality
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    doubleCokernelMap (F.map b) (F.map c) (mapOperatorCommutes F b c h)
        (F.map b') (F.map c') (mapOperatorCommutes F b' c' h') (F.map u)
        (mapOperatorSquare F b b' u hb) (mapOperatorSquare F c c' u hc) ≫
      doubleCokernelComparison F b' c' h' =
      doubleCokernelComparison F b c h ≫
        F.map (doubleCokernelMap b c h b' c' h' u hb hc) := by
  apply doubleCokernel_hom_ext _ _ _
  calc
    doubleCokernelπ _ _ _ ≫ (_ ≫ doubleCokernelComparison F b' c' h') =
        (F.map u ≫ doubleCokernelπ _ _ _) ≫ doubleCokernelComparison F b' c' h' := by
      rw [← Category.assoc, doubleCokernelπ_map]
    _ = F.map u ≫ F.map (doubleCokernelπ b' c' h') := by
      rw [Category.assoc, doubleCokernelπ_comparison]
    _ = F.map (u ≫ doubleCokernelπ b' c' h') := (F.map_comp _ _).symm
    _ = F.map (doubleCokernelπ b c h ≫
        doubleCokernelMap b c h b' c' h' u hb hc) := by rw [doubleCokernelπ_map]
    _ = F.map (doubleCokernelπ b c h) ≫
        F.map (doubleCokernelMap b c h b' c' h' u hb hc) := F.map_comp _ _
    _ = (doubleCokernelπ _ _ _ ≫ doubleCokernelComparison F b c h) ≫
        F.map (doubleCokernelMap b c h b' c' h' u hb hc) := by
      rw [doubleCokernelπ_comparison]
    _ = doubleCokernelπ _ _ _ ≫ (doubleCokernelComparison F b c h ≫
        F.map (doubleCokernelMap b c h b' c' h' u hb hc)) := Category.assoc _ _ _

/-- Coefficient-transformation naturality earns the original double-kernel square. -/
theorem doubleKernelComparison_coefficient (α : F ⟶ G)
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    α.app (doubleKernel b c h) ≫ doubleKernelComparison G b c h =
      doubleKernelComparison F b c h ≫
        doubleKernelMap (F.map b) (F.map c) (mapOperatorCommutes F b c h)
          (G.map b) (G.map c) (mapOperatorCommutes G b c h) (α.app X)
          (α.naturality b) (α.naturality c) := by
  apply doubleKernel_hom_ext _ _ _
  simpa only [Category.assoc, doubleKernelComparison_ι, doubleKernelMap_ι,
    doubleKernelComparison_ι_assoc] using (α.naturality (doubleKernelι b c h)).symm

/-- Coefficient-transformation naturality earns the original double-cokernel square. -/
theorem doubleCokernelComparison_coefficient (α : F ⟶ G)
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleCokernelMap (F.map b) (F.map c) (mapOperatorCommutes F b c h)
        (G.map b) (G.map c) (mapOperatorCommutes G b c h) (α.app X)
        (α.naturality b) (α.naturality c) ≫ doubleCokernelComparison G b c h =
      doubleCokernelComparison F b c h ≫ α.app (doubleCokernel b c h) := by
  apply doubleCokernel_hom_ext _ _ _
  calc
    doubleCokernelπ _ _ _ ≫ (_ ≫ doubleCokernelComparison G b c h) =
        (α.app X ≫ doubleCokernelπ _ _ _) ≫ doubleCokernelComparison G b c h := by
      rw [← Category.assoc, doubleCokernelπ_map]
    _ = α.app X ≫ G.map (doubleCokernelπ b c h) := by
      rw [Category.assoc, doubleCokernelπ_comparison]
    _ = F.map (doubleCokernelπ b c h) ≫ α.app (doubleCokernel b c h) :=
      (α.naturality (doubleCokernelπ b c h)).symm
    _ = (doubleCokernelπ _ _ _ ≫ doubleCokernelComparison F b c h) ≫
        α.app (doubleCokernel b c h) := by rw [doubleCokernelπ_comparison]
    _ = doubleCokernelπ _ _ _ ≫ (doubleCokernelComparison F b c h ≫
        α.app (doubleCokernel b c h)) := Category.assoc _ _ _

end CategoryTheory.Limits.CommutingOperators
