/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefectRows

/-!
# Original-row naturality of the coefficient-defect sequence

An original short-complex morphism φ : S → T induces the native kernel map on
S.g and T.g. Its coefficient image and the mapped kernel map commute with the
two native kernel comparisons. Postcomposition therefore acts on all three
fixed-source defect quotients and preserves their exact row. The maps are
obtained from φ itself; there is no independent naturality-square hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.KernelCoefficientDefects

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S T : ShortComplex C} [HasKernel S.g] [HasKernel T.g]
  (P : C) (F : C ⥤ D) [F.Additive]
  [HasKernel (F.map S.g)] [HasKernel (F.map T.g)]

/-- The native kernel-comparison square for an original row map φ is
F(ker φ) ⋆ κ_T = κ_S ⋆ ker(Fφ). -/
theorem kernelComparison_row_square (φ : S ⟶ T) :
    F.map (kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm) ≫ kernelComparison T.g F =
      kernelComparison S.g F ≫
        kernel.map (F.map S.g) (F.map T.g) (F.map φ.τ₂) (F.map φ.τ₃)
          (by rw [← F.map_comp, φ.comm₂₃.symm, F.map_comp]) := by
  exact (kernelComparison_comp_kernel_map S.g F T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm).symm

/-- The original row map acts on source defects by postcomposition with F(ker φ). -/
def sourceDefectRowMap (φ : S ⟶ T) :
    sourceDefect (S := S) P F →+ sourceDefect (S := T) P F :=
  QuotientAddGroup.map (sourceImage (S := S) P F) (sourceImage (S := T) P F)
    (Preadditive.rightComp (F.obj P)
      (F.map (kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm))) (by
        rintro z ⟨k, rfl⟩
        exact ⟨k ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm, F.map_comp _ _⟩)

/-- The mapped original row acts on combined coefficient obstructions by ker(Fφ). -/
def coefficientDefectRowMap (φ : S ⟶ T) :
    ((F.obj P ⟶ kernel (F.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) P F).range) →+
    ((F.obj P ⟶ kernel (F.map T.g)) ⧸
      (kernelFiberCoefficientHomMap (S := T) P F).range) :=
  QuotientAddGroup.map (kernelFiberCoefficientHomMap (S := S) P F).range
    (kernelFiberCoefficientHomMap (S := T) P F).range
    (Preadditive.rightComp (F.obj P)
      (kernel.map (F.map S.g) (F.map T.g) (F.map φ.τ₂) (F.map φ.τ₃)
        (by rw [← F.map_comp, φ.comm₂₃.symm, F.map_comp]))) (by
      rintro z ⟨k, rfl⟩
      refine ⟨k ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm, ?_⟩
      change F.map (k ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm) ≫
          kernelComparison T.g F =
        (F.map k ≫ kernelComparison S.g F) ≫ _
      rw [F.map_comp, Category.assoc, kernelComparison_row_square, ← Category.assoc])

/-- The same mapped row acts on comparison defects; its well-definedness uses
only the native comparison square. -/
def comparisonDefectRowMap (φ : S ⟶ T) :
    comparisonDefect (S := S) P F →+ comparisonDefect (S := T) P F :=
  QuotientAddGroup.map
    (Preadditive.rightComp (F.obj P) (kernelComparison S.g F)).range
    (Preadditive.rightComp (F.obj P) (kernelComparison T.g F)).range
    (Preadditive.rightComp (F.obj P)
      (kernel.map (F.map S.g) (F.map T.g) (F.map φ.τ₂) (F.map φ.τ₃)
        (by rw [← F.map_comp, φ.comm₂₃.symm, F.map_comp]))) (by
      rintro z ⟨b, rfl⟩
      refine ⟨b ≫ F.map (kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm), ?_⟩
      change (b ≫ F.map (kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm)) ≫
          kernelComparison T.g F = (b ≫ kernelComparison S.g F) ≫ _
      rw [Category.assoc, kernelComparison_row_square, ← Category.assoc])

/-- A source-defect representative b is transported by its actual original kernel map. -/
@[simp]
theorem sourceDefectRowMap_mk (φ : S ⟶ T) (b : F.obj P ⟶ F.obj (kernel S.g)) :
    sourceDefectRowMap P F φ (QuotientAddGroup.mk b) =
      QuotientAddGroup.mk
        (b ≫ F.map (kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm)) := by
  rfl

/-- A combined representative is transported by the actual mapped kernel map. -/
@[simp]
theorem coefficientDefectRowMap_mk (φ : S ⟶ T) (k : F.obj P ⟶ kernel (F.map S.g)) :
    coefficientDefectRowMap P F φ (QuotientAddGroup.mk k) =
      QuotientAddGroup.mk (k ≫
        kernel.map (F.map S.g) (F.map T.g) (F.map φ.τ₂) (F.map φ.τ₃)
          (by rw [← F.map_comp, φ.comm₂₃.symm, F.map_comp])) := by
  rfl

/-- A comparison representative is transported by the same mapped kernel map. -/
@[simp]
theorem comparisonDefectRowMap_mk (φ : S ⟶ T) (k : F.obj P ⟶ kernel (F.map S.g)) :
    comparisonDefectRowMap P F φ (QuotientAddGroup.mk k) =
      QuotientAddGroup.mk (k ≫
        kernel.map (F.map S.g) (F.map T.g) (F.map φ.τ₂) (F.map φ.τ₃)
          (by rw [← F.map_comp, φ.comm₂₃.symm, F.map_comp])) := by
  rfl

/-- The source-to-combined map is natural in the original short complex. -/
theorem sourceDefectMap_row (φ : S ⟶ T) (x : sourceDefect (S := S) P F) :
    coefficientDefectRowMap P F φ (sourceDefectMap (S := S) P F x) =
      sourceDefectMap (S := T) P F (sourceDefectRowMap P F φ x) := by
  refine QuotientAddGroup.induction_on x ?_
  intro b
  rw [sourceDefectMap_mk, coefficientDefectRowMap_mk,
    sourceDefectRowMap_mk, sourceDefectMap_mk]
  apply congrArg QuotientAddGroup.mk
  symm
  rw [Category.assoc, kernelComparison_row_square, ← Category.assoc]

/-- The combined-to-comparison map is natural in the original short complex. -/
theorem comparisonDefectMap_row (φ : S ⟶ T)
    (x : (F.obj P ⟶ kernel (F.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) P F).range) :
    comparisonDefectRowMap P F φ (comparisonDefectMap (S := S) P F x) =
      comparisonDefectMap (S := T) P F (coefficientDefectRowMap P F φ x) := by
  refine QuotientAddGroup.induction_on x ?_
  intro k
  rfl

/-- An original short-complex map gives a morphism of the exact three-defect rows. -/
def defectShortComplexRowMap (φ : S ⟶ T) :
    defectShortComplex (S := S) P F ⟶ defectShortComplex (S := T) P F where
  τ₁ := AddCommGrpCat.ofHom (sourceDefectRowMap P F φ)
  τ₂ := AddCommGrpCat.ofHom (coefficientDefectRowMap P F φ)
  τ₃ := AddCommGrpCat.ofHom (comparisonDefectRowMap P F φ)
  comm₁₂ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    exact (sourceDefectMap_row P F φ x).symm
  comm₂₃ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    exact (comparisonDefectMap_row P F φ x).symm

end CategoryTheory.ShortComplex.KernelCoefficientDefects
