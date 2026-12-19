/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingAffineCoordinates
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Ring

/-!
# Splitting coordinates over ZMod eight

The biproduct row over `ZMod 8` has distinct splittings with
coordinates zero and twice the identity. Multiplication by four
kills the second coordinate and is not monic; multiplication by
three is its own inverse and reflects coordinate equality.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OriginalSplittingZModEightDifferenceControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.Splitting

abbrev C := ModuleCat.{0} (ZMod 8)
abbrev V : C := ModuleCat.of (ZMod 8) (ZMod 8)

/-- The biproduct inclusion-projection short complex over `ZMod 8`. -/
abbrev S : ShortComplex C :=
  ShortComplex.mk (biprod.inl : V ⟶ V ⊞ V) (biprod.snd : V ⊞ V ⟶ V) (by simp)

/-- The biproduct splitting with first projection and last inclusion. -/
abbrev initial : S.Splitting := Splitting.ofHasBinaryBiproduct V V

/-- Multiplication by two on the free `ZMod 8` module. -/
def twice : V ⟶ V := 𝟙 V + 𝟙 V

/-- Multiplication by four on the free `ZMod 8` module. -/
def four : V ⟶ V := twice + twice

/-- Multiplication by three on the free `ZMod 8` module. -/
def three : V ⟶ V := 𝟙 V + twice

/-- Modify the biproduct splitting by twice the identity. -/
def second : S.Splitting := modify initial twice

/-- Multiplication by two is nonzero on `ZMod 8`. -/
theorem twice_ne_zero : twice ≠ 0 := by
  intro h
  have hx := congrArg (fun a : V ⟶ V => a.hom (1 : ZMod 8)) h
  norm_num [twice] at hx
  exact (by decide : (2 : ZMod 8) ≠ 0) hx

/-- The modified splitting differs from the biproduct splitting. -/
theorem second_ne_initial : second ≠ initial := by
  intro h
  have hd : difference initial second = 0 := by
    rw [h]
    exact (difference_eq_zero_iff initial initial).mpr rfl
  rw [second, difference_modify] at hd
  exact twice_ne_zero hd

/-- Multiplication by two followed by multiplication by four is zero on `ZMod 8`. -/
theorem twice_comp_four_zero : twice ≫ four = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x + x) + (x + x) + ((x + x) + (x + x)) = 0
  calc
    (x + x) + (x + x) + ((x + x) + (x + x)) = (8 : ZMod 8) * x := by ring
    _ = 0 := by
      have h8 : (8 : ZMod 8) = 0 := by decide
      rw [h8, zero_mul]

/-- The difference of the two splittings is annihilated by multiplication by four. -/
theorem second_difference_comp_four_zero : difference initial second ≫ four = 0 := by
  rw [second, difference_modify, twice_comp_four_zero]

/-- Multiplication by four is not monic on `ZMod 8`. -/
theorem four_not_mono : ¬ Mono four := by
  intro h
  letI := h
  have hz : twice = 0 := by
    apply (cancel_mono four).mp
    rw [twice_comp_four_zero, Limits.zero_comp]
  exact twice_ne_zero hz

/-- Multiplication by three is its own inverse on `ZMod 8`. -/
theorem three_comp_three : three ≫ three = 𝟙 V := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x + (x + x)) + ((x + (x + x)) + (x + (x + x))) = x
  calc
    (x + (x + x)) + ((x + (x + x)) + (x + (x + x))) = (9 : ZMod 8) * x := by ring
    _ = x := by
      have h9 : (9 : ZMod 8) = 1 := by decide
      rw [h9, one_mul]

/-- Postcomposition by multiplication by three reflects equality of maps. -/
theorem comp_three_eq_iff (a b : V ⟶ V) : a ≫ three = b ≫ three ↔ a = b := by
  constructor
  · intro h
    have hw := congrArg (fun z : V ⟶ V => z ≫ three) h
    simpa only [Category.assoc, three_comp_three, Category.comp_id] using hw
  · rintro rfl
    rfl

/-- Postcomposition by multiplication by three annihilates a splitting difference exactly when
the splittings agree. -/
theorem splitting_difference_comp_three_zero_iff (s t : S.Splitting) :
    difference s t ≫ three = 0 ↔ s = t := by
  calc
    difference s t ≫ three = 0 ↔ difference s t ≫ three = 0 ≫ three := by
      rw [Limits.zero_comp]
    _ ↔ difference s t = 0 := comp_three_eq_iff _ _
    _ ↔ s = t := difference_eq_zero_iff s t

end OriginalSplittingZModEightDifferenceControls
