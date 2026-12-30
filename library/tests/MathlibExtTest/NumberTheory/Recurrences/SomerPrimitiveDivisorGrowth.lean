/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorGrowth
import Mathlib.Tactic.LinearCombination

open MetaMathlibExt

-- The roots 4 and 2 give a noncoprime pair. Either order must work.
example : ∃ (g : ℕ) (W : ℕ → ℤ), 0 < g ∧ (g : ℤ) ∣ 8 ∧ ∀ n : ℕ, 0 < n →
    W n ≠ 0 ∧ (g : ℤ) ^ n * W n = 4 * lucasU ⟨6, 8, by decide⟩ n ^ 2 := by
  let L : LucasSequenceParams := ⟨6, 8, by decide⟩
  have ho (α β : ℂ) (hs : α + β = L.p) (hp : α * β = L.q) (_ : β ≠ 0)
      (k : ℕ) (hk : 0 < k) : (α / β) ^ k ≠ 1 := by
    norm_num [L] at hs hp
    have h : (α - 2) * (α - 4) = 0 := by linear_combination α * hs - hp
    intro he
    have hnorm := congrArg norm he
    rw [norm_pow, norm_one, norm_div] at hnorm
    rcases mul_eq_zero.mp h with h | h
    · have ha := sub_eq_zero.mp h
      have hb : β = 4 := by linear_combination hs - ha
      rw [ha, hb, Complex.norm_ofNat, Complex.norm_ofNat] at hnorm
      exact (pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 2 / 4) (by norm_num) hk.ne').ne hnorm
    · have ha := sub_eq_zero.mp h
      have hb : β = 2 := by linear_combination hs - ha
      rw [ha, hb, Complex.norm_ofNat, Complex.norm_ofNat] at hnorm
      exact (one_lt_pow₀ (by norm_num : (1 : ℝ) < 4 / 2) hk.ne').ne' hnorm
  obtain ⟨g, T, W, c, hg, hd, _, _, _, _, hw, _⟩ := Somer.normalized_growth L ho
  refine ⟨g, W, hg, hd, fun n hn ↦ ⟨(hw n hn).2.2.1, ?_⟩⟩
  simpa [L] using (hw n hn).2.2.2.1
