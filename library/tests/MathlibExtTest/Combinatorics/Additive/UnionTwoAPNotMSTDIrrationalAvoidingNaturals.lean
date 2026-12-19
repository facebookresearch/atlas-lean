/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Additive.RealProgressionFinsetFacts
import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDIrrationalAvoidingNaturals

open MetaMathlibExt
open scoped Pointwise

private theorem interval_three : realIntervalSet 3 = ({0, 1, 2} : Finset ℝ) := by
  ext z
  simp only [mem_realIntervalSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨2, by decide, by norm_num⟩

-- Enumerate the sumset and difference set for a singleton progression starting at 5/2.
-- In particular, the sum 5 and the differences ±(5/2) all occur.
example :
    let A := realIntervalSet 3 ∪ realAPSet (5 / 2) 0 (Real.sqrt 2)
    (A + A).card = 9 ∧ (A - A).card = 11 := by
  classical
  dsimp only
  rw [interval_three, realAPSet_zero]
  have hA : ({0, 1, 2} : Finset ℝ) ∪ {5 / 2} = {0, 1, 2, 5 / 2} := by
    ext z
    simp
  rw [hA]
  let A : Finset ℝ := {0, 1, 2, 5 / 2}
  change (A + A).card = 9 ∧ (A - A).card = 11
  have hs : A + A = ({0, 1, 2, 5 / 2, 3, 7 / 2, 4, 9 / 2, 5} : Finset ℝ) := by
    change Finset.image₂ (· + ·) A A = _
    ext z
    simp only [A, Finset.image₂_insert_left, Finset.image₂_insert_right, Finset.image₂_singleton,
      Finset.image_insert, Finset.image_singleton, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    norm_num [or_assoc, or_comm, or_left_comm]
  have hd : A - A = ({0, 1, -1, 2, -2, 1 / 2, -(1 / 2), 3 / 2, -(3 / 2), 5 / 2, -(5 / 2)} :
      Finset ℝ) := by
    change Finset.image₂ (· - ·) A A = _
    ext z
    simp only [A, Finset.image₂_insert_left, Finset.image₂_insert_right, Finset.image₂_singleton,
      Finset.image_insert, Finset.image_singleton, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    norm_num [or_assoc, or_comm, or_left_comm]
  rw [hs, hd]
  norm_num [Finset.card_insert_eq_ite, Finset.mem_insert, Finset.mem_singleton]

-- The public result applies also to the two-term progression with step √2.
example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet (5 / 2) 1 (Real.sqrt 2)) := by
  have hx : (5 / 2 : ℝ) ∉ Set.range ((↑) : ℕ → ℝ) := by
    rintro ⟨i, hi⟩
    have hi' : (i : ℝ) * 2 = 5 := (eq_div_iff (by norm_num)).mp hi
    have : i * 2 = 5 := by exact_mod_cast hi'
    omega
  have hirr := irrational_sqrt_two
  apply not_isMSTDSet_intervalAP_irrational_of_forall_not_nat 3 1 (5 / 2) (Real.sqrt 2)
    (by decide) hx hirr (Real.sqrt_pos.2 (by norm_num)) (by norm_num)
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hi'
  · simpa using hx
  · obtain rfl : i = 1 := by omega
    rintro ⟨k, hk⟩
    exact (hirr.ratCast_add (5 / 2)).ne_nat k (by simpa using hk.symm)
