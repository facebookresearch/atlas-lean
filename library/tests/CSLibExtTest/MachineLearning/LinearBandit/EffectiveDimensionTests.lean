/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.LinearBandit.EffectiveDimension
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Effective dimension tests

* One entry: the effective dimension is `1` for every positive entry and every horizon.
* No index satisfies the inequality: for the single entry `λ₁ = -2` and `T = 1` the right side is
  `1 / log (1 / 2) < 0`, so not even `d = 1` qualifies and the effective dimension is `0`.
* A tie at the threshold: for `λ = (1, 1 / log 2)` and `T = 1` the right side is `1 / log 2`, which
  the second index meets with equality, so the effective dimension is `2`; with the factor `d` in
  place of `d - 1` it would be `1`.
* Horizon `0`: the right side is `0`, so the same `λ` has effective dimension `1`, and the
  effective dimension then stays `2` for every horizon from `1` on.
* Just above the threshold: for `λ = (1, 2 / log 2)` and `T = 1` the effective dimension is `1`.
* An unordered family: for `λ = (1, 100, 1 / 2)` and `T = 1` the second index fails the inequality
  but the third satisfies it, so the effective dimension is `3`.
-/

namespace CSLibExtTest.MachineLearning.LinearBandit.EffectiveDimension

open Real Cslib.MachineLearning.LinearBandit

/-- With one positive entry, the effective dimension is `1`. -/
example (lam : Fin 1 → ℝ) (hpos : 0 < lam 0) (T : ℕ) : effectiveDimension lam T = 1 :=
  le_antisymm (effectiveDimension_le lam T) (one_le_effectiveDimension hpos T)

/-- With the single entry `-2` and the horizon `1`, the right side is `1 / log (1 / 2)`, which is
negative, so no index satisfies the inequality and the effective dimension is `0`. -/
example : effectiveDimension ![-2] 1 = 0 := by
  have hempty : (Finset.univ.filter fun j : Fin 1 ↦
      (j : ℝ) * (![-2] : Fin 1 → ℝ) j ≤ ((1 : ℕ) : ℝ) / log (1 + (1 : ℕ) / (![-2] : Fin 1 → ℝ) 0)) =
      ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _
    fin_cases j
    norm_num
    exact log_neg (by norm_num) (by norm_num)
  rw [effectiveDimension, hempty, Finset.sup_empty]
  rfl

theorem log_two_le_one : log 2 ≤ 1 := log_two_lt_d9.le.trans (by norm_num)

theorem one_le_inv_log_two : 1 ≤ (log 2)⁻¹ := (one_le_inv₀ (log_pos one_lt_two)).2 log_two_le_one

/-- The family `(1, 1 / log 2)`, whose second entry is the right side for the horizon `1`. -/
noncomputable def tie : Fin 2 → ℝ := ![1, 1 / log 2]

theorem tie_pos : 0 < tie 0 := by simp [tie]

theorem tie_monotone : Monotone tie := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [tie, one_le_inv_log_two]

/-- The tie counts: the second index satisfies the inequality with equality. -/
theorem effectiveDimension_tie_one : effectiveDimension tie 1 = 2 :=
  le_antisymm (effectiveDimension_le tie 1)
    (le_effectiveDimension (lam := tie) (T := 1) (j := 1) (by norm_num [tie]))

/-- At the horizon `0` the right side is `0`, which the second entry exceeds. -/
theorem effectiveDimension_tie_zero : effectiveDimension tie 0 = 1 := by
  have hfail : ¬ (((1 : Fin 2) : ℕ) : ℝ) * tie 1 ≤ ((0 : ℕ) : ℝ) / log (1 + (0 : ℕ) / tie 0) := by
    norm_num [tie, log_pos one_lt_two]
  have h1 := (mul_le_iff_lt_effectiveDimension tie_pos tie_monotone (T := 0) 1).not.1 hfail
  have h2 := one_le_effectiveDimension tie_pos 0
  simp only [Fin.val_one] at h1
  omega

/-- From the horizon `1` on, the effective dimension of the same family stays `2`. -/
example (T : ℕ) (hT : 1 ≤ T) : effectiveDimension tie T = 2 :=
  le_antisymm (effectiveDimension_le tie T)
    (effectiveDimension_tie_one.symm.le.trans (effectiveDimension_mono tie_pos hT))

/-- Just above the threshold, the second index fails and the effective dimension is `1`. -/
example : effectiveDimension ![1, 2 / log 2] 1 = 1 := by
  have hlog := log_pos (one_lt_two : (1 : ℝ) < 2)
  have hmono : Monotone (![1, 2 / log 2] : Fin 2 → ℝ) := by
    intro i j hij
    have : 1 ≤ 2 / log 2 := (one_le_div hlog).2 (log_two_le_one.trans one_le_two)
    fin_cases i <;> fin_cases j <;> simp_all
  have hfail : ¬ (((1 : Fin 2) : ℕ) : ℝ) * (![1, 2 / log 2] : Fin 2 → ℝ) 1 ≤
      ((1 : ℕ) : ℝ) / log (1 + (1 : ℕ) / (![1, 2 / log 2] : Fin 2 → ℝ) 0) := by
    norm_num
    rw [inv_eq_one_div]
    exact div_lt_div_of_pos_right one_lt_two hlog
  have h1 := (mul_le_iff_lt_effectiveDimension (by simp) hmono 1).not.1 hfail
  have h2 := one_le_effectiveDimension (lam := ![1, 2 / log 2]) (by simp) 1
  simp only [Fin.val_one] at h1
  omega

/-- An unordered family: the second index fails the inequality, the third satisfies it, and the
effective dimension is the largest index that does. -/
example : (1 : ℝ) / log (1 + 1 / 1) < 1 * (![1, 100, 1 / 2] : Fin 3 → ℝ) 1 ∧
    effectiveDimension ![1, 100, 1 / 2] 1 = 3 := by
  have hlog := log_pos (one_lt_two : (1 : ℝ) < 2)
  refine ⟨?_, le_antisymm (effectiveDimension_le _ 1)
    (le_effectiveDimension (lam := ![1, 100, 1 / 2]) (T := 1) (j := 2) ?_)⟩
  · norm_num
    rw [inv_lt_comm₀ hlog (by norm_num)]
    have := log_two_gt_d9
    norm_num at this ⊢
    linarith
  · norm_num
    exact one_le_inv_log_two

end CSLibExtTest.MachineLearning.LinearBandit.EffectiveDimension
