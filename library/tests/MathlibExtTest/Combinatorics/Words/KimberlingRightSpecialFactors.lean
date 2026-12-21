/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.Combinatorics.Words.KimberlingRightSpecialFactors

/-!
# The first interval of lengths with two right-special factors

Length three belongs to the first interval, but its right endpoint four does not.
-/

namespace MetaMathlibExt

example : (rightSpecialFactors kimberlingWord 3).ncard = 2 :=
  (rightSpecialFactors_kimberlingWord_ncard_eq_two_iff 3).2 ⟨0, Or.inl (by decide)⟩

example : (rightSpecialFactors kimberlingWord 4).ncard ≠ 2 := by
  have one_le (f : ℕ → ℕ) (t : ℕ) : f 1 ≤ ∑ j ∈ Finset.range (t + 2), f j := by
    induction t with
    | zero => simp [Finset.sum_range_succ]
    | succ t ih =>
      rw [Finset.sum_range_succ]
      exact ih.trans (Nat.le_add_right _ _)
  intro h
  obtain ⟨i, h | h⟩ := (rightSpecialFactors_kimberlingWord_ncard_eq_two_iff 4).1 h
  · cases i with
    | zero => exact (by decide : ¬ (4 < (∑ j ∈ Finset.range 1,
          (kimberlingBlock (2 * j + 1)).length) + (kimberlingBlock 0).length)) h.2
    | succ i =>
      have hh : (kimberlingBlock 3).length ≤ 4 :=
        (one_le (fun j => (kimberlingBlock (2 * j + 1)).length) i).trans h.1
      exact (by decide : ¬ (kimberlingBlock 3).length ≤ 4) hh
  · have hh : (kimberlingBlock 2).length ≤ 4 :=
      (one_le (fun j => (kimberlingBlock (2 * j)).length) i).trans h.1
    exact (by decide : ¬ (kimberlingBlock 2).length ≤ 4) hh

-- The block-length recurrence gives `K_2 = 2 · 3 + 2 · 1 = 8`.
example : (kimberlingBlock 2).length = 8 := by
  rw [length_kimberlingBlock_add_two]
  decide

-- Length three lies in the first window `2 S_0 < n ≤ 2 S_0 + K_0`, so it has two right-special
-- factors.
example : (rightSpecialFactors kimberlingWord 3).ncard = 2 :=
  (rightSpecialFactors_kimberlingWord_ncard 3).trans (ite_eq_left ⟨0, by decide⟩)

-- Length two lies below every window, so it has a single right-special factor.
example : (rightSpecialFactors kimberlingWord 2).ncard = 1 := by
  refine (rightSpecialFactors_kimberlingWord_ncard 2).trans (ite_eq_right ?_)
  rintro ⟨m, h, -⟩
  have h₀ : (kimberlingBlock 0).length ≤
      ∑ j ∈ Finset.range (m + 1), (kimberlingBlock j).length :=
    Finset.single_le_sum (f := fun j => (kimberlingBlock j).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.succ_pos m))
  have h₁ : (kimberlingBlock 0).length = 1 := rfl
  omega

end MetaMathlibExt
