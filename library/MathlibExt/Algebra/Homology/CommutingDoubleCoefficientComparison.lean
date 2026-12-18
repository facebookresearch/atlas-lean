/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CommutingDoubleInterchange
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Actual coefficient comparisons of double kernels and cokernels

A zero-preserving coefficient functor maps the two original zero equations.
The actual double-kernel and double-cokernel universal properties therefore
give comparison maps, before any exactness assumption. Their directions
are the native kernel/cokernel directions and their readouts are original
inclusions/projections. An arbitrary nonflat coefficient is not assumed to
make either comparison invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.Limits.CommutingOperators

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasKernels D] [HasCokernels D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] {X Y : C}

/-- A coefficient functor preserves the actual commuting original operator equation. -/
theorem mapOperatorCommutes (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    F.map b ≫ F.map c = F.map c ≫ F.map b := by
  rw [← F.map_comp, ← F.map_comp, h]

/-- A coefficient functor preserves an actual original operator square. -/
theorem mapOperatorSquare (b : X ⟶ X) (b' : Y ⟶ Y) (u : X ⟶ Y)
    (h : b ≫ u = u ≫ b') : F.map b ≫ F.map u = F.map u ≫ F.map b' := by
  rw [← F.map_comp, ← F.map_comp, h]

/-- The original image inclusion earns the actual double-kernel comparison. -/
def doubleKernelComparison (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    F.obj (doubleKernel b c h) ⟶
      doubleKernel (F.map b) (F.map c) (mapOperatorCommutes F b c h) :=
  doubleKernelLift _ _ _ (F.map (doubleKernelι b c h))
    (by rw [← F.map_comp, doubleKernelι_comp_first, F.map_zero])
    (by rw [← F.map_comp, doubleKernelι_comp_second, F.map_zero])

/-- The kernel comparison retains the mapped original total inclusion. -/
@[reassoc (attr := simp)]
theorem doubleKernelComparison_ι (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleKernelComparison F b c h ≫
        doubleKernelι (F.map b) (F.map c) (mapOperatorCommutes F b c h) =
      F.map (doubleKernelι b c h) :=
  doubleKernelLift_ι _ _ _ _ _ _

/-- The original image projection earns the actual double-cokernel comparison. -/
def doubleCokernelComparison (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleCokernel (F.map b) (F.map c) (mapOperatorCommutes F b c h) ⟶
      F.obj (doubleCokernel b c h) :=
  doubleCokernelDesc _ _ _ (F.map (doubleCokernelπ b c h))
    (by rw [← F.map_comp, first_comp_doubleCokernelπ, F.map_zero])
    (by rw [← F.map_comp, second_comp_doubleCokernelπ, F.map_zero])

/-- The cokernel comparison retains the mapped original total projection. -/
@[reassoc (attr := simp)]
theorem doubleCokernelπ_comparison (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleCokernelπ (F.map b) (F.map c) (mapOperatorCommutes F b c h) ≫
        doubleCokernelComparison F b c h =
      F.map (doubleCokernelπ b c h) :=
  doubleCokernelπ_desc _ _ _ _ _ _

/-- Original zero-preserving identity coefficients give the identity kernel comparison. -/
theorem doubleKernelComparison_id (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleKernelComparison (𝟭 C) b c h = 𝟙 (doubleKernel b c h) := by
  apply doubleKernel_hom_ext b c h
  simp only [doubleKernelComparison_ι, Functor.id_map, Category.id_comp]

/-- Original zero-preserving identity coefficients give the identity cokernel comparison. -/
theorem doubleCokernelComparison_id (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleCokernelComparison (𝟭 C) b c h = 𝟙 (doubleCokernel b c h) := by
  apply doubleCokernel_hom_ext b c h
  simp only [doubleCokernelπ_comparison, Functor.id_map, Category.comp_id]

end CategoryTheory.Limits.CommutingOperators
