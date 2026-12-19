/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefectRows

/-!
# Original-source naturality of coefficient defects

An original map u : Q → P induces precomposition by F(u) on the two target Hom
spaces. The native functor law preserves the source image, and associativity
preserves the comparison image. Consequently all three defect quotients, and
their exact row, vary contravariantly in the original source object. The maps use
u and F(u) themselves rather than a separately provided transport square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.KernelCoefficientDefects

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S : ShortComplex C} [HasKernel S.g] (P : C)
  (F : C ⥤ D) [F.Additive] [HasKernel (F.map S.g)]

variable {Q R : C}

/-- An original map u : Q → P induces a source-defect map by precomposition with F(u). -/
def sourceDefectPrecomp (u : Q ⟶ P) :
    sourceDefect (S := S) P F →+ sourceDefect (S := S) Q F :=
  QuotientAddGroup.map (sourceImage (S := S) P F) (sourceImage (S := S) Q F)
    (Preadditive.leftComp (F.obj (kernel S.g)) (F.map u)) (by
      rintro z ⟨k, rfl⟩
      exact ⟨u ≫ k, F.map_comp u k⟩)

/-- The same original u induces precomposition on the combined coefficient quotient. -/
def coefficientDefectPrecomp (u : Q ⟶ P) :
    ((F.obj P ⟶ kernel (F.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) P F).range) →+
    ((F.obj Q ⟶ kernel (F.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) Q F).range) :=
  QuotientAddGroup.map (kernelFiberCoefficientHomMap (S := S) P F).range
    (kernelFiberCoefficientHomMap (S := S) Q F).range
    (Preadditive.leftComp (kernel (F.map S.g)) (F.map u)) (by
      rintro z ⟨k, rfl⟩
      refine ⟨u ≫ k, ?_⟩
      change F.map (u ≫ k) ≫ kernelComparison S.g F =
        F.map u ≫ (F.map k ≫ kernelComparison S.g F)
      rw [F.map_comp, Category.assoc])

/-- Original precomposition preserves the comparison image and its quotient. -/
def comparisonDefectPrecomp (u : Q ⟶ P) :
    comparisonDefect (S := S) P F →+ comparisonDefect (S := S) Q F :=
  QuotientAddGroup.map
    (Preadditive.rightComp (F.obj P) (kernelComparison S.g F)).range
    (Preadditive.rightComp (F.obj Q) (kernelComparison S.g F)).range
    (Preadditive.leftComp (kernel (F.map S.g)) (F.map u)) (by
      rintro z ⟨v, rfl⟩
      exact ⟨F.map u ≫ v, Category.assoc _ _ _⟩)

/-- On a representative v, original-source transport is [v] ↦ [F(u) ⋆ v]. -/
@[simp]
theorem sourceDefectPrecomp_mk (u : Q ⟶ P) (v : F.obj P ⟶ F.obj (kernel S.g)) :
    sourceDefectPrecomp (S := S) P F u (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (F.map u ≫ v) := by
  rfl

/-- The combined quotient uses the same original-source precomposition formula. -/
@[simp]
theorem coefficientDefectPrecomp_mk (u : Q ⟶ P)
    (v : F.obj P ⟶ kernel (F.map S.g)) :
    coefficientDefectPrecomp (S := S) P F u (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (F.map u ≫ v) := by
  rfl

/-- The comparison quotient uses the same original-source precomposition formula. -/
@[simp]
theorem comparisonDefectPrecomp_mk (u : Q ⟶ P)
    (v : F.obj P ⟶ kernel (F.map S.g)) :
    comparisonDefectPrecomp (S := S) P F u (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (F.map u ≫ v) := by
  rfl

/-- Original-source transport commutes with the source-to-combined defect map. -/
theorem sourceDefectMap_precomp (u : Q ⟶ P) (x : sourceDefect (S := S) P F) :
    coefficientDefectPrecomp (S := S) P F u (sourceDefectMap (S := S) P F x) =
      sourceDefectMap (S := S) Q F (sourceDefectPrecomp (S := S) P F u x) := by
  refine QuotientAddGroup.induction_on x ?_
  intro v
  rw [sourceDefectMap_mk, coefficientDefectPrecomp_mk,
    sourceDefectPrecomp_mk, sourceDefectMap_mk, Category.assoc]

/-- Original-source transport commutes with the combined-to-comparison map. -/
theorem comparisonDefectMap_precomp (u : Q ⟶ P)
    (x : (F.obj P ⟶ kernel (F.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) P F).range) :
    comparisonDefectPrecomp (S := S) P F u (comparisonDefectMap (S := S) P F x) =
      comparisonDefectMap (S := S) Q F (coefficientDefectPrecomp (S := S) P F u x) := by
  refine QuotientAddGroup.induction_on x ?_
  intro v
  rfl

/-- Identity original maps act identically on source-defect classes. -/
@[simp]
theorem sourceDefectPrecomp_id (x : sourceDefect (S := S) P F) :
    sourceDefectPrecomp (S := S) P F (𝟙 P) x = x := by
  refine QuotientAddGroup.induction_on x ?_
  intro v
  rw [sourceDefectPrecomp_mk, F.map_id, Category.id_comp]

/-- Two original maps retain their contravariant composition order. -/
theorem sourceDefectPrecomp_comp (u : Q ⟶ P) (v : R ⟶ Q)
    (x : sourceDefect (S := S) P F) :
    sourceDefectPrecomp (S := S) Q F v (sourceDefectPrecomp (S := S) P F u x) =
      sourceDefectPrecomp (S := S) P F (v ≫ u) x := by
  refine QuotientAddGroup.induction_on x ?_
  intro k
  rw [sourceDefectPrecomp_mk, sourceDefectPrecomp_mk,
    sourceDefectPrecomp_mk, F.map_comp, Category.assoc]

/-- An original-source map induces a morphism of the exact three-defect rows. -/
def defectShortComplexPrecomp (u : Q ⟶ P) :
    defectShortComplex (S := S) P F ⟶ defectShortComplex (S := S) Q F where
  τ₁ := AddCommGrpCat.ofHom (sourceDefectPrecomp (S := S) P F u)
  τ₂ := AddCommGrpCat.ofHom (coefficientDefectPrecomp (S := S) P F u)
  τ₃ := AddCommGrpCat.ofHom (comparisonDefectPrecomp (S := S) P F u)
  comm₁₂ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    exact (sourceDefectMap_precomp (S := S) P F u x).symm
  comm₂₃ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    exact (comparisonDefectMap_precomp (S := S) P F u x).symm

end CategoryTheory.ShortComplex.KernelCoefficientDefects
