/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HeterogeneousJointFunctorComparison
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Exact transport from the actual heterogeneous product and kernel diagrams

The actual joint comparisons factor through the canonical product/coproduct
comparison and the canonical single kernel/cokernel comparison. Preservation
of these two original diagrams earns invertibility. No comparison Iso or
global preservation of kernels is part of the input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasKernels D] [HasCokernels D] [HasBinaryProducts D] [HasBinaryCoproducts D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] {X Y Z : C}

/-- The original two-equation product is retained by the canonical product comparison. -/
theorem mapJointProduct_square (b : X ⟶ Y) (c : X ⟶ Z) :
    F.map (prod.lift b c) ≫ prodComparison F Y Z =
      𝟙 (F.obj X) ≫ prod.lift (F.map b) (F.map c) := by
  apply prod.hom_ext
  · simp only [Category.assoc, prodComparison_fst, ← F.map_comp,
      prod.lift_fst, Category.id_comp]
  · simp only [Category.assoc, prodComparison_snd, ← F.map_comp,
      prod.lift_snd, Category.id_comp]

/-- The original two-image coproduct is retained by the canonical coproduct comparison. -/
theorem mapJointCoproduct_square (b : Y ⟶ X) (c : Z ⟶ X) :
    coprodComparison F Y Z ≫ F.map (coprod.desc b c) =
      coprod.desc (F.map b) (F.map c) ≫ 𝟙 (F.obj X) := by
  apply coprod.hom_ext
  · simp only [← Category.assoc, inl_coprodComparison, ← F.map_comp,
      coprod.inl_desc, Category.comp_id]
  · simp only [← Category.assoc, inr_coprodComparison, ← F.map_comp,
      coprod.inr_desc, Category.comp_id]

/-- The actual joint-kernel comparison factors through the two native original diagrams. -/
theorem jointKernelComparison_factor (b : X ⟶ Y) (c : X ⟶ Z) :
    jointKernelComparison F b c = kernelComparison (prod.lift b c) F ≫
      kernel.map (F.map (prod.lift b c)) (prod.lift (F.map b) (F.map c))
        (𝟙 (F.obj X)) (prodComparison F Y Z) (mapJointProduct_square F b c) := by
  apply jointKernel_hom_ext (F.map b) (F.map c)
  rw [jointKernelComparison_ι]
  change F.map (kernel.ι (prod.lift b c)) =
    (kernelComparison (prod.lift b c) F ≫
      kernel.map (F.map (prod.lift b c)) (prod.lift (F.map b) (F.map c))
        (𝟙 (F.obj X)) (prodComparison F Y Z) (mapJointProduct_square F b c)) ≫
          kernel.ι (prod.lift (F.map b) (F.map c))
  rw [Category.assoc, kernel.map, kernel.lift_ι, ← Category.assoc,
    kernelComparison_comp_ι, Category.comp_id]

/-- The actual joint-cokernel comparison factors through the same two dual native diagrams. -/
theorem jointCokernelComparison_factor (b : Y ⟶ X) (c : Z ⟶ X) :
    jointCokernelComparison F b c =
      cokernel.map (coprod.desc (F.map b) (F.map c)) (F.map (coprod.desc b c))
        (coprodComparison F Y Z) (𝟙 (F.obj X)) (mapJointCoproduct_square F b c).symm ≫
          cokernelComparison (coprod.desc b c) F := by
  apply jointCokernel_hom_ext (F.map b) (F.map c)
  rw [jointCokernelπ_comparison]
  change F.map (cokernel.π (coprod.desc b c)) =
    cokernel.π (coprod.desc (F.map b) (F.map c)) ≫
      (cokernel.map (coprod.desc (F.map b) (F.map c)) (F.map (coprod.desc b c))
        (coprodComparison F Y Z) (𝟙 (F.obj X)) (mapJointCoproduct_square F b c).symm ≫
          cokernelComparison (coprod.desc b c) F)
  rw [← Category.assoc, cokernel.map, cokernel.π_desc,
    Category.id_comp, π_comp_cokernelComparison]

/-- Preservation of the actual product and joint-kernel diagrams earns exact transport. -/
theorem jointKernelComparison_isIso (b : X ⟶ Y) (c : X ⟶ Z)
    [PreservesLimit (pair Y Z) F] [PreservesLimit (parallelPair (prod.lift b c) 0) F] :
    IsIso (jointKernelComparison F b c) := by
  rw [jointKernelComparison_factor]
  infer_instance

/-- Preservation of the actual coproduct and joint-cokernel diagrams earns dual transport. -/
theorem jointCokernelComparison_isIso (b : Y ⟶ X) (c : Z ⟶ X)
    [PreservesColimit (pair Y Z) F] [PreservesColimit (parallelPair (coprod.desc b c) 0) F] :
    IsIso (jointCokernelComparison F b c) := by
  rw [jointCokernelComparison_factor]
  infer_instance

/-- The exact heterogeneous kernel coefficient Iso is the actual proved comparison. -/
def jointKernelCoefficientIso (b : X ⟶ Y) (c : X ⟶ Z)
    [PreservesLimit (pair Y Z) F] [PreservesLimit (parallelPair (prod.lift b c) 0) F] :
    F.obj (jointKernel b c) ≅ jointKernel (F.map b) (F.map c) := by
  letI := jointKernelComparison_isIso F b c
  exact asIso (jointKernelComparison F b c)

/-- The exact heterogeneous cokernel coefficient Iso retains the native comparison direction. -/
def jointCokernelCoefficientIso (b : Y ⟶ X) (c : Z ⟶ X)
    [PreservesColimit (pair Y Z) F] [PreservesColimit (parallelPair (coprod.desc b c) 0) F] :
    jointCokernel (F.map b) (F.map c) ≅ F.obj (jointCokernel b c) := by
  letI := jointCokernelComparison_isIso F b c
  exact asIso (jointCokernelComparison F b c)

end CategoryTheory.Limits.JointEquations
