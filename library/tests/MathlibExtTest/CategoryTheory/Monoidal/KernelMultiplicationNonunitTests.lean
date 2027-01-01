/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.KernelMultiplication
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Tactic.NormNum

/-!
# A multiplication-compatible morphism that does not preserve the unit

The zero endomorphism of the tensor unit in integer modules preserves multiplication
and fails to preserve the ambient unit. Its native kernel has a nonzero product: the
kernel lift of the original integer one is idempotent after the external unit isomorphism.
The kernel is used without a unit or monoid instance.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace MathlibExtTest.KernelMultiplicationNonunit

private abbrev C := ModuleCat.{0} ℤ
private abbrev I : C := 𝟙_ C
private abbrev ε : I ⟶ I := 0
private lemma ε_mul : MonObj.mul (X := I) ≫ ε =
    (ε ⊗ₘ ε) ≫ MonObj.mul (X := I) := by
  simp only [ε, comp_zero, MonoidalPreadditive.zero_tensor, zero_comp]
private abbrev K : C := kernel ε
private abbrev inclusion : K ⟶ I := kernel.ι ε
private def originalOne : I ⟶ K := kernel.lift ε (𝟙 I) (by simp [ε])
private lemma originalOne_inclusion : originalOne ≫ inclusion = 𝟙 I := kernel.lift_ι _ _ _
private abbrev product : K ⊗ K ⟶ K :=
  CategoryTheory.MonoidalCategory.kernelMul ε ε_mul

private lemma ε_not_unital : ¬ IsMonHom ε := by
  intro h
  letI : IsMonHom ε := h
  have he := IsMonHom.one_hom ε
  have hv := ConcreteCategory.congr_hom he (1 : ℤ)
  change (0 : ℤ) = 1 at hv
  norm_num at hv
private lemma originalOne_ne_zero : originalOne ≠ 0 := by
  intro h
  have he := originalOne_inclusion
  rw [h, zero_comp] at he
  have hv := ConcreteCategory.congr_hom he (1 : ℤ)
  change (0 : ℤ) = 1 at hv
  norm_num at hv
private lemma originalOne_square : (originalOne ⊗ₘ originalOne) ≫ product =
    (λ_ I).hom ≫ originalOne := by
  apply (cancel_mono inclusion).1
  simp only [Category.assoc, CategoryTheory.MonoidalCategory.kernelMul_ι,
    originalOne_inclusion]
  rw [← Category.assoc, tensorHom_comp_tensorHom, originalOne_inclusion]
  have hmul : MonObj.mul (X := I) = (λ_ I).hom := rfl
  simp only [id_tensorHom, whiskerLeft_id, Category.id_comp, Category.comp_id, hmul]
private lemma originalOne_square_ne_zero : (originalOne ⊗ₘ originalOne) ≫ product ≠ 0 := by
  intro h
  have hz : originalOne = 0 := by
    apply (cancel_epi (λ_ I).hom).1
    simpa only [comp_zero] using originalOne_square.symm.trans h
  exact originalOne_ne_zero hz

example : MonObj.mul (X := I) ≫ ε = (ε ⊗ₘ ε) ≫ MonObj.mul (X := I) := ε_mul
example : ¬ IsMonHom ε := ε_not_unital
example : (originalOne ⊗ₘ originalOne) ≫ product = (λ_ I).hom ≫ originalOne :=
  originalOne_square
example : (originalOne ⊗ₘ originalOne) ≫ product ≠ 0 := originalOne_square_ne_zero
example : (product ▷ K) ≫ product = (α_ K K K).hom ≫ (K ◁ product) ≫ product :=
  CategoryTheory.MonoidalCategory.kernelMul_assoc ε ε_mul

end MathlibExtTest.KernelMultiplicationNonunit
