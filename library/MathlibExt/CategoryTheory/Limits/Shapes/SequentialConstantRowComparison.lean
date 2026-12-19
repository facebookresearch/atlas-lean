/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialConstantRowPrimitive

/-!
# Original Roos classes and constant-row obstruction comparison kernels

The augmented-product row obstruction kills every original Difference and
therefore descends through the same native lim-one cokernel. A tower map
commuting with a constant-row reader induces its actual augmented-product
cokernel comparison. The Roos-class square gives a canonical map from the
kernel of that lim-one comparison into the kernel of the row comparison.
No injectivity or vanishing of either comparison is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    {S : ℕᵒᵖ ⥤ C} {B : C} (h : S ⟶ (Functor.const ℕᵒᵖ).obj B)

local notation "CB" => Functor.obj (Functor.const ℕᵒᵖ) B

/-- Every original source Difference has zero augmented-product row class. -/
theorem sequentialConstantRowObstruction_difference :
    sequentialDifference S ≫ sequentialProductMap h ≫
        sequentialConstantDifferenceSection B ≫
          cokernel.π (sequentialConstantRowAugmentedMap h) = 0 := by
  let v := sequentialConstantRowPrimitive h (sequentialDifference S)
  have hw : (sequentialProductMap h - v) ≫ sequentialDifference CB = 0 := by
    rw [sub_comp, sequentialConstantRowPrimitive_difference,
      sequentialDifference_naturality, sub_self]
  let a := kernel.lift (sequentialDifference CB) (sequentialProductMap h - v) hw
  have ha : a ≫ kernel.ι (sequentialDifference CB) = sequentialProductMap h - v :=
    kernel.lift_ι _ _ _
  have hf : biprod.lift (𝟙 (sequentialProduct S)) (-a) ≫
      sequentialConstantRowAugmentedMap h = v := by
    rw [sequentialConstantRowAugmentedMap, biprod.lift_desc, Category.id_comp, neg_comp, ha]
    abel
  have hv : v ≫ cokernel.π (sequentialConstantRowAugmentedMap h) = 0 := by
    rw [← hf, Category.assoc, cokernel.condition, comp_zero]
  simpa only [v, sequentialConstantRowPrimitive, Category.assoc] using hv

/-- The original row obstruction descends through the original native Difference cokernel. -/
def sequentialConstantRowLimOneMap :
    sequentialLimOne S ⟶ cokernel (sequentialConstantRowAugmentedMap h) :=
  cokernel.desc (sequentialDifference S)
    (sequentialProductMap h ≫ sequentialConstantDifferenceSection B ≫
      cokernel.π (sequentialConstantRowAugmentedMap h))
    (sequentialConstantRowObstruction_difference h)

/-- The native quotient projection retains the original row primitive and augmented cokernel. -/
@[reassoc]
theorem sequentialConstantRowLimOneMap_π :
    sequentialLimOneπ S ≫ sequentialConstantRowLimOneMap h =
      sequentialProductMap h ≫ sequentialConstantDifferenceSection B ≫
        cokernel.π (sequentialConstantRowAugmentedMap h) :=
  cokernel.π_desc _ _ _

/-- Every actual product defect has the same row class before and after the Roos quotient. -/
theorem sequentialConstantRowObstruction_class {P : C} (z : P ⟶ sequentialProduct S) :
    z ≫ sequentialLimOneπ S ≫ sequentialConstantRowLimOneMap h =
      sequentialConstantRowObstruction h z := by
  simp only [sequentialConstantRowLimOneMap_π, sequentialConstantRowObstruction,
    sequentialConstantRowPrimitive, Category.assoc]

section Comparison

variable {T : ℕᵒᵖ ⥤ C} (k : T ⟶ (Functor.const ℕᵒᵖ).obj B) (σ : S ⟶ T)

/-- The original tower map preserves both the product row and compatible constant summands. -/
@[reassoc]
theorem sequentialConstantRowAugmentedMap_comparison :
    biprod.map (sequentialProductMap σ) (𝟙 (kernel (sequentialDifference CB))) ≫
        sequentialConstantRowAugmentedMap k = sequentialConstantRowAugmentedMap (σ ≫ k) := by
  apply biprod.hom_ext'
  · simpa only [sequentialConstantRowAugmentedMap, Category.assoc, biprod.inl_map_assoc,
      biprod.inl_desc] using sequentialProductMap_comp σ k
  · simp only [sequentialConstantRowAugmentedMap, Category.assoc, biprod.inr_map_assoc,
      biprod.inr_desc, Category.id_comp]

/-- The actual augmented-product cokernel comparison is induced by the original tower map. -/
def sequentialConstantRowCokernelComparison :
    cokernel (sequentialConstantRowAugmentedMap (σ ≫ k)) ⟶
      cokernel (sequentialConstantRowAugmentedMap k) :=
  cokernel.map (sequentialConstantRowAugmentedMap (σ ≫ k))
    (sequentialConstantRowAugmentedMap k)
    (biprod.map (sequentialProductMap σ) (𝟙 (kernel (sequentialDifference CB)))) (𝟙 _) (by
      rw [Category.comp_id]
      exact (sequentialConstantRowAugmentedMap_comparison k σ).symm)

/-- The comparison retains the same literal augmented cokernel projection. -/
@[reassoc]
theorem sequentialConstantRowCokernelComparison_π :
    cokernel.π (sequentialConstantRowAugmentedMap (σ ≫ k)) ≫
        sequentialConstantRowCokernelComparison k σ =
      cokernel.π (sequentialConstantRowAugmentedMap k) := by
  dsimp only [sequentialConstantRowCokernelComparison, cokernel.map]
  simpa only [Category.id_comp] using cokernel.π_desc _ _ _

/-- Actual product defects retain their row class through the original tower comparison. -/
theorem sequentialConstantRowObstruction_comparison {P : C} (z : P ⟶ sequentialProduct S) :
    sequentialConstantRowObstruction (σ ≫ k) z ≫ sequentialConstantRowCokernelComparison k σ =
      sequentialConstantRowObstruction k (z ≫ sequentialProductMap σ) := by
  simp only [sequentialConstantRowObstruction, sequentialConstantRowPrimitive, Category.assoc,
    sequentialConstantRowCokernelComparison_π]
  rw [← sequentialProductMap_comp]
  simp only [Category.assoc]

/-- The original lim-one comparison and the actual row-cokernel comparison form a square. -/
@[reassoc]
theorem sequentialConstantRowLimOneMap_comparison :
    sequentialLimOneMap σ ≫ sequentialConstantRowLimOneMap k =
      sequentialConstantRowLimOneMap (σ ≫ k) ≫ sequentialConstantRowCokernelComparison k σ := by
  apply (cancel_epi (sequentialLimOneπ S)).1
  simp only [Category.assoc, sequentialLimOneπ_comp_map_assoc,
    sequentialConstantRowLimOneMap_π, sequentialConstantRowLimOneMap_π_assoc,
    sequentialConstantRowCokernelComparison_π]
  rw [← sequentialProductMap_comp]
  simp only [Category.assoc]

/-- An actual kernel class maps into the actual row-comparison kernel. -/
def sequentialConstantRowComparisonKernelMap :
    kernel (sequentialLimOneMap σ) ⟶ kernel (sequentialConstantRowCokernelComparison k σ) :=
  kernel.lift (sequentialConstantRowCokernelComparison k σ)
    (kernel.ι (sequentialLimOneMap σ) ≫ sequentialConstantRowLimOneMap (σ ≫ k)) (by
      rw [Category.assoc, ← sequentialConstantRowLimOneMap_comparison,
        ← Category.assoc, kernel.condition, zero_comp])

/-- The kernel map preserves the original Roos-class and literal row-cokernel reader. -/
@[reassoc]
theorem sequentialConstantRowComparisonKernelMap_ι :
    sequentialConstantRowComparisonKernelMap k σ ≫
        kernel.ι (sequentialConstantRowCokernelComparison k σ) =
      kernel.ι (sequentialLimOneMap σ) ≫ sequentialConstantRowLimOneMap (σ ≫ k) :=
  kernel.lift_ι _ _ _

end Comparison

end CategoryTheory.Limits
