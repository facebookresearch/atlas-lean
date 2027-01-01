/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulTensorBraiding
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Regression tests for Koszul braiding of tensor complexes

These tests construct the braiding and evaluate it on one bidegree summand with its
shape sign. They check naturality in both complex maps and the double-braiding
identity in a symmetric monoidal category.
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe w v u

namespace MathlibExtTest.Algebra.Homology.KoszulTensorBraiding

noncomputable def koszulTensorBraidingIso_client
    (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [(curriedTensor C).Additive]
    [∀ T : C, ((curriedTensor C).obj T).Additive]
    (I : Type w) [AddCommMonoid I] [DecidableEq I]
    (c : ComplexShape I) [c.TensorSigns] [TotalComplexShapeSymmetry c c c]
    [BraidedCategory C]
    (K L : HomologicalComplex C c) [HasTensor K L] [HasTensor L K] :
    tensorObj K L ≅ tensorObj L K :=
  HomologicalComplex.koszulTensorBraidingIso K L

theorem ιTensorObj_koszulTensorBraidingIso_hom_client
    (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [(curriedTensor C).Additive]
    [∀ T : C, ((curriedTensor C).obj T).Additive]
    (I : Type w) [AddCommMonoid I] [DecidableEq I]
    (c : ComplexShape I) [c.TensorSigns] [TotalComplexShapeSymmetry c c c]
    [BraidedCategory C]
    (K L : HomologicalComplex C c) [HasTensor K L] [HasTensor L K]
    (p q n : I) (h : p + q = n) :
    ιTensorObj K L p q n h ≫
        (HomologicalComplex.koszulTensorBraidingIso K L).hom.f n =
      c.σ c c p q •
        ((β_ (K.X p) (L.X q)).hom ≫
          ιTensorObj L K q p n (by rw [add_comm, h])) :=
  HomologicalComplex.ιTensorObj_koszulTensorBraidingIso_hom K L p q n h

theorem koszulTensorBraidingIso_hom_naturality_client
    (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [(curriedTensor C).Additive]
    [∀ T : C, ((curriedTensor C).obj T).Additive]
    (I : Type w) [AddCommMonoid I] [DecidableEq I]
    (c : ComplexShape I) [c.TensorSigns] [TotalComplexShapeSymmetry c c c]
    [BraidedCategory C]
    (K L K' L' : HomologicalComplex C c)
    [HasTensor K L] [HasTensor L K]
    [HasTensor K' L'] [HasTensor L' K']
    (f : K ⟶ K') (g : L ⟶ L') :
    tensorHom f g ≫ (HomologicalComplex.koszulTensorBraidingIso K' L').hom =
      (HomologicalComplex.koszulTensorBraidingIso K L).hom ≫ tensorHom g f :=
  HomologicalComplex.koszulTensorBraidingIso_hom_naturality f g

theorem koszulTensorBraidingIso_hom_hom_client
    (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [(curriedTensor C).Additive]
    [∀ T : C, ((curriedTensor C).obj T).Additive]
    (I : Type w) [AddCommMonoid I] [DecidableEq I]
    (c : ComplexShape I) [c.TensorSigns] [TotalComplexShapeSymmetry c c c]
    [SymmetricCategory C] [TotalComplexShapeSymmetrySymmetry c c c]
    (K L : HomologicalComplex C c) [HasTensor K L] [HasTensor L K] :
    (HomologicalComplex.koszulTensorBraidingIso K L).hom ≫
        (HomologicalComplex.koszulTensorBraidingIso L K).hom = 𝟙 _ :=
  HomologicalComplex.koszulTensorBraidingIso_hom_hom K L

end MathlibExtTest.Algebra.Homology.KoszulTensorBraiding
