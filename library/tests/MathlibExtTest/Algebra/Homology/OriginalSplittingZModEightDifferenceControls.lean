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
# Actual ZMod eight splitting differences and noninvertible coefficient loss

The native binary-biproduct row has a supplied original splitting.
The zero and twice-identity endpoint coordinates give two actual distinct
splitting choices. Multiplication by four on the endpoint kills the
second coordinate and is not monic, whereas multiplication by three
reflects every coordinate through its actual scalar inverse. These
are original module maps on native splitting choices, not assumed
comparison or preservation outcomes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OriginalSplittingZModEightDifferenceControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.Splitting

abbrev C := ModuleCat.{0} (ZMod 8)
abbrev V : C := ModuleCat.of (ZMod 8) (ZMod 8)

/-- The original row uses the native binary-biproduct first inclusion and last projection. -/
abbrev S : ShortComplex C :=
  ShortComplex.mk (biprod.inl : V ⟶ V ⊞ V) (biprod.snd : V ⊞ V ⟶ V) (by simp)

/-- The original splitting is the native binary-biproduct splitting. -/
abbrev initial : S.Splitting := Splitting.ofHasBinaryBiproduct V V

/-- The original nonzero endpoint coordinate is multiplication by two. -/
def twice : V ⟶ V := 𝟙 V + 𝟙 V

/-- The original endpoint coefficient is multiplication by four. -/
def four : V ⟶ V := twice + twice

/-- The original endpoint coefficient is multiplication by three. -/
def three : V ⟶ V := 𝟙 V + twice

/-- The actual supplied splitting choice retains multiplication-by-two coordinate. -/
def second : S.Splitting := originalModify initial twice

/-- The original twice coordinate is nonzero on the unit of ZMod eight. -/
theorem twice_ne_zero : twice ≠ 0 := by
  intro h
  have hx := congrArg (fun a : V ⟶ V => a.hom (1 : ZMod 8)) h
  norm_num [twice] at hx

/-- The actual original modified splitting differs from its initial choice. -/
theorem second_ne_initial : second ≠ initial := by
  intro h
  have hd : originalDifference initial second = 0 := by
    rw [h]
    exact (originalDifference_eq_zero_iff initial initial).mpr rfl
  rw [second, originalDifference_modify] at hd
  exact twice_ne_zero hd

/-- Multiplication by four kills the actual original nonzero splitting coordinate. -/
theorem twice_comp_four_zero : twice ≫ four = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x + x) + (x + x) + ((x + x) + (x + x)) = 0
  calc
    (x + x) + (x + x) + ((x + x) + (x + x)) = (8 : ZMod 8) * x := by ring
    _ = 0 := by norm_num

/-- The original nonzero splitting difference is invisible after the actual coefficient four. -/
theorem second_difference_comp_four_zero : originalDifference initial second ≫ four = 0 := by
  rw [second, originalDifference_modify, twice_comp_four_zero]

/-- The actual coefficient four is not monic on the original endpoint object. -/
theorem four_not_mono : ¬ Mono four := by
  intro h
  letI := h
  have hz : twice = 0 := by
    apply (cancel_mono four).mp
    rw [twice_comp_four_zero, Limits.zero_comp]
  exact twice_ne_zero hz

/-- Actual multiplication by three is its own inverse over ZMod eight. -/
theorem three_comp_three : three ≫ three = 𝟙 V := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x + (x + x)) + ((x + (x + x)) + (x + (x + x))) = x
  calc
    (x + (x + x)) + ((x + (x + x)) + (x + (x + x))) = (9 : ZMod 8) * x := by ring
    _ = x := by norm_num

/-- The actual coefficient three reflects original endpoint-coordinate equality. -/
theorem comp_three_eq_iff (a b : V ⟶ V) : a ≫ three = b ≫ three ↔ a = b := by
  constructor
  · intro h
    have hw := congrArg (fun z : V ⟶ V => z ≫ three) h
    simpa only [Category.assoc, three_comp_three, Category.comp_id] using hw
  · rintro rfl
    rfl

/-- The actual coefficient three reflects equality of the original supplied splitting choices. -/
theorem splitting_difference_comp_three_zero_iff (s t : S.Splitting) :
    originalDifference s t ≫ three = 0 ↔ s = t := by
  calc
    originalDifference s t ≫ three = 0 ↔ originalDifference s t ≫ three = 0 ≫ three := by
      rw [Limits.zero_comp]
    _ ↔ originalDifference s t = 0 := comp_three_eq_iff _ _
    _ ↔ s = t := originalDifference_eq_zero_iff s t

end OriginalSplittingZModEightDifferenceControls
