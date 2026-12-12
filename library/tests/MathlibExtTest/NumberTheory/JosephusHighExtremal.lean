/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.JosephusHighExtremal

open MetaMathlibExt MathlibExt.NumberTheory.JosephusWanted

-- At the smallest allowed high extremal point, the final linear step lands on a fixed point.
example : josephus 2 3 = 3 := by
  have hh : IsHighExtremal 2 1 :=
    (isHighExtremal_iff_lt_add (by decide) (by decide)).2 (by norm_num [josephus_one])
  have h2 : josephus 2 2 = 1 := by norm_num [josephus_one, josephus_succ]
  have h := josephus_add_eq_of_high 2 1 1 (by decide) (by decide) hh (by norm_num [h2])
  simpa [h2] using h

-- Here the starting value is 2 and the floor bound is 9. The next step wraps back to 1.
example : josephus 3 30 = 29 ∧ josephus 3 31 = 1 := by
  have h20 : josephus 3 20 = 20 := by norm_num [josephus_one, josephus_succ]
  have hh : IsHighExtremal 3 20 :=
    (isHighExtremal_iff_lt_add (by decide) (by decide)).2 (by norm_num [h20])
  have h21 : josephus 3 21 = 2 := by
    rw [show 21 = 20 + 1 by decide, josephus_succ 3 20 (by decide) (by decide), h20]
  have h := josephus_add_eq_of_high 3 20 9 (by decide) (by decide) hh (by norm_num [h21])
  refine ⟨by simpa [h21] using h, ?_⟩
  norm_num [josephus_one, josephus_succ]

-- Compute the survivors from the public recurrence, independently of the extremal formulas.
private theorem four_values : josephus 4 5 = 1 ∧ josephus 4 6 = 5 ∧ josephus 4 7 = 2 ∧
    josephus 4 8 = 6 ∧ josephus 4 9 = 1 := by
  norm_num [josephus_one, josephus_succ]

-- No borrow (r = 2, J₄(5) = 1): the first later low point is 7, with survivor 2.
example :
    let r : ℕ := 5 % 3
    let c : ℕ := if r < josephus 4 5 then 1 else 0
    let next : ℕ := (4 * 5 - r) / 3 - c + 1
    c = 0 ∧ next = 7 ∧ 5 < next ∧ IsLowExtremal 4 next ∧
      (∀ m, 5 < m → m < next → ¬ IsLowExtremal 4 m) ∧
      (josephus 4 next : ℤ) = 4 - (next : ℤ) + josephus 4 5 + 4 * ((5 - josephus 4 5) / 3) := by
  obtain ⟨h5, h6, h7, -, -⟩ := four_values
  dsimp only
  norm_num [h5, h7, isLowExtremal_iff_le]
  intro m hm hm'
  have : m = 6 := by omega
  subst m
  norm_num [h6, isLowExtremal_iff_le]

-- One borrow (r = 1, J₄(7) = 2): the first later low point is 9, with survivor 1.
example :
    let r : ℕ := 7 % 3
    let c : ℕ := if r < josephus 4 7 then 1 else 0
    let next : ℕ := (4 * 7 - r) / 3 - c + 1
    c = 1 ∧ next = 9 ∧ 7 < next ∧ IsLowExtremal 4 next ∧
      (∀ m, 7 < m → m < next → ¬ IsLowExtremal 4 m) ∧
      (josephus 4 next : ℤ) = 4 - (next : ℤ) + josephus 4 7 + 4 * ((7 - josephus 4 7) / 3) := by
  obtain ⟨-, -, h7, h8, h9⟩ := four_values
  dsimp only
  norm_num [h7, h9, isLowExtremal_iff_le]
  intro m hm hm'
  have : m = 8 := by omega
  subst m
  norm_num [h8, isLowExtremal_iff_le]

-- The excluded equation (19) gives 3 rather than 1 at the end of the first wrap for k = 2.
example : josephus 2 2 = 1 ∧
    (josephus 2 2 : ℤ) ≠ 2 * 2 + josephus 2 2 - (2 - 1) * 2 := by
  norm_num [josephus_one, josephus_succ]

-- Client of the public theorem at the no-borrow starting point.
example : IsLowExtremal 4 7 := by
  have h5 := four_values.1
  have hl : IsLowExtremal 4 5 :=
    (isLowExtremal_iff_le (by decide) (by decide)).2 (by norm_num [h5])
  have h := (josephus_next_low_extremal 4 5 (by decide) (by decide) hl).2.1
  norm_num [h5] at h
  exact h
