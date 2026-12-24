/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingAffineCoordinates
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Tensor images of integer splitting differences

Two splittings of the integer biproduct row differ by twice the
identity. Tensoring with `ZMod 2` identifies their images because
that difference maps to zero. Both images remain splittings of
the mapped short exact row.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OriginalIntegerSplittingTensorDifferenceControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex MonoidalCategory
open CategoryTheory.ShortComplex.Splitting

abbrev C := ModuleCat.{0} ℤ
abbrev Z : C := ModuleCat.of ℤ ℤ
abbrev T : C := ModuleCat.of ℤ (ZMod 2)
abbrev H : C ⥤ C := tensorRight T

/-- The biproduct inclusion-projection short complex of integer modules. -/
abbrev S : ShortComplex C :=
  ShortComplex.mk (biprod.inl : Z ⟶ Z ⊞ Z) (biprod.snd : Z ⊞ Z ⟶ Z) (by simp)

/-- The biproduct splitting with first projection and last inclusion. -/
abbrev initial : S.Splitting := Splitting.ofHasBinaryBiproduct Z Z

/-- Multiplication by two on the free integer module. -/
def twice : Z ⟶ Z := 𝟙 Z + 𝟙 Z

/-- Modify the integer biproduct splitting by twice the identity. -/
def second : S.Splitting := modify initial twice

/-- Multiplication by two is nonzero on the integers. -/
theorem twice_ne_zero : twice ≠ 0 := by
  intro h
  have hx := congrArg (fun a : Z ⟶ Z => a.hom (1 : ℤ)) h
  norm_num [twice] at hx

/-- The modified integer splitting differs from the biproduct splitting. -/
theorem second_ne_initial : second ≠ initial := by
  intro h
  have hw := congrArg (difference initial) h
  rw [second, difference_modify] at hw
  have hz : difference initial initial = 0 :=
    (difference_eq_zero_iff initial initial).mpr rfl
  rw [hz] at hw
  exact twice_ne_zero hw

/-- Tensoring with `ZMod 2` sends multiplication by two to zero. -/
theorem tensor_twice_zero : H.map twice = 0 := by
  rw [twice, H.map_add, H.map_id]
  apply (cancel_mono (λ_ T).hom).mp
  simp only [Preadditive.add_comp, Category.id_comp, Limits.zero_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y : ZMod 2 := (λ_ T).hom.hom x
  change y + y = 0
  rw [← two_mul]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

/-- The difference between the mapped splittings vanishes after tensoring with `ZMod 2`. -/
theorem tensor_originalDifference_zero :
    difference (initial.map H) (second.map H) = 0 := by
  rw [← map_difference, second, difference_modify, tensor_twice_zero]

/-- Tensoring with `ZMod 2` identifies the two splittings. -/
theorem tensor_originalSplittings_equal : initial.map H = second.map H :=
  (difference_eq_zero_iff _ _).mp tensor_originalDifference_zero

/-- The integer biproduct row is short exact. -/
theorem original_shortExact : S.ShortExact := initial.shortExact

/-- Tensoring the integer biproduct row with `ZMod 2` preserves its splitting and short
exactness. -/
theorem tensor_shortExact : (S.map H).ShortExact := (initial.map H).shortExact

/-- The second mapped splitting also proves short exactness of the tensor row. -/
theorem tensor_second_shortExact : (S.map H).ShortExact := (second.map H).shortExact

/-- The integer splittings are distinct, their tensor images agree, and the tensor row is short
exact. -/
theorem tensor_choice_loss_with_shortExact :
    second ≠ initial ∧ initial.map H = second.map H ∧ (S.map H).ShortExact :=
  ⟨second_ne_initial, tensor_originalSplittings_equal, tensor_shortExact⟩

end OriginalIntegerSplittingTensorDifferenceControls
