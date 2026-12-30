/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Real.Sqrt
import MathlibExt.GroupTheory.PiecewiseProjectiveGroup

/-! # Tests for the finitely presented group of piecewise projective maps -/

namespace MathlibExtTest.GroupTheory.PiecewiseProjectiveGroup

open MathlibExt.GroupTheory MathlibExt.GroupTheory.PiecewiseProjectiveGroup

-- The first splitting on each of its four pieces.
example : act (splitGen 0) (-1) = -1 ∧ act (splitGen 0) (1 / 2) = 1 / 3 ∧
    act (splitGen 0) (3 / 2) = 2 / 3 ∧ act (splitGen 0) 3 = 2 := by
  simp only [act_split_apply, Nat.cast_zero, sub_zero, add_zero]
  refine ⟨splitMap_nonpos (by norm_num), ?_, ?_, ?_⟩
  · rw [splitMap_first (by norm_num) (by norm_num)]; norm_num
  · rw [splitMap_second (by norm_num) (by norm_num)]; norm_num
  · rw [splitMap_last (by norm_num)]; norm_num

-- The doubling of index `n` moves the middle of the interval from `n` to `n + 1`, so it is not
-- trivial.
private theorem doubleGen_ne_one (n : ℕ) : doubleGen n ≠ 1 := by
  intro h
  have h1 := act_double_apply n (n + 1 / 2)
  rw [h, add_sub_cancel_left, doubleMap_first (by norm_num) (by norm_num)] at h1
  norm_num at h1
  linarith

-- The last factor of the relation between a doubling and the splittings cannot be left out.
example (i : ℕ) : doubleGen i * splitGen i * splitGen i * doubleGen (i + 1) ≠
    splitGen i * splitGen (i + 1) * doubleGen i := by
  rw [relations.double_split_split i, Ne, mul_eq_left]
  exact doubleGen_ne_one _

-- Two consecutive splittings do not commute.
example : splitGen 1 * splitGen 0 ≠ splitGen 0 * splitGen 1 := by
  rw [relations.split_split 0 1 one_pos, Ne, mul_right_inj]
  intro h
  have h1 := act_split_apply 2 (5 / 2)
  have h2 := act_split_apply 1 (5 / 2)
  rw [h, h2, splitMap_second (by norm_num) (by norm_num),
    splitMap_first (by norm_num) (by norm_num)] at h1
  norm_num at h1

-- Sequences that satisfy the relations define homomorphisms, for example the total exponent of
-- the splittings.
example : ∃ f : Grp →* Multiplicative ℤ,
    ∀ n, f (splitGen n) = Multiplicative.ofAdd 1 ∧ f (doubleGen n) = 1 := by
  have h : Relations (fun _ => Multiplicative.ofAdd (1 : ℤ)) (fun _ => 1) := by
    constructor <;> simp
  exact ⟨lift h, by simp⟩

-- An element that acts trivially on the line is trivial.
example {g : Grp} (h : ∀ t, act g t = t) : g = 1 :=
  act_injective (by ext t; simp [h t])

-- The first involution exchanges the square roots of two, and an element of the extended group
-- does the same.
example : ∃ h : ExtGrp, extAct h √2 = -√2 := by
  obtain ⟨h, hh⟩ := exists_extAct_eq_involution 0 irrational_sqrt_two
  refine ⟨h, hh.self_of_nhds.trans ?_⟩
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [involution, div_eq_iff irrational_sqrt_two.ne_zero]
  linarith

-- Any two elements satisfy a nontrivial relation.
example (x y : Grp) : ∃ w : FreeGroup (Fin 2), w ≠ 1 ∧ FreeGroup.lift ![x, y] w = 1 := by
  by_contra! h
  exact not_injective_of_freeGroup _
    ((injective_iff_map_eq_one _).2 fun w hw => by_contra fun h' => h w h' hw)

-- The group is infinite, since finite groups are amenable.
example : Infinite Grp :=
  not_finite_iff_infinite.mp fun _ => not_isAmenable_grp (isAmenable_of_finite Grp)

end MathlibExtTest.GroupTheory.PiecewiseProjectiveGroup
