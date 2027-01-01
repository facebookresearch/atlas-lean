/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Avoidance probabilities on a fixed-size layer -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Logarithmic estimates for sampling without replacement -/

section


private lemma choose_ratio_succ {a b i : ℕ} (hi : i < b) (hb : b ≤ a) :
    (b.choose (i + 1) : ℝ) / a.choose (i + 1) =
      ((b.choose i : ℝ) / a.choose i) * ((b - (i : ℝ)) / (a - (i : ℝ))) := by
  have hia := hi.trans_le hb
  have h₁ : (b.choose (i + 1) : ℝ) * (i + 1) = b.choose i * (b - (i : ℝ)) := by
    rw [← Nat.cast_sub hi.le]
    exact_mod_cast Nat.choose_succ_right_eq b i
  have h₂ : (a.choose (i + 1) : ℝ) * (i + 1) = a.choose i * (a - (i : ℝ)) := by
    rw [← Nat.cast_sub hia.le]
    exact_mod_cast Nat.choose_succ_right_eq a i
  have hpos : (0 : ℝ) < a - i := sub_pos.mpr (by exact_mod_cast hia)
  have h₃ : (0 : ℝ) < a.choose (i + 1) := by exact_mod_cast Nat.choose_pos hia
  have h₄ : (0 : ℝ) < a.choose i := by exact_mod_cast Nat.choose_pos hia.le
  field_simp
  linear_combination (b.choose (i + 1) : ℝ) * -h₂ + (a.choose (i + 1) : ℝ) * h₁

private lemma log_step_bounds {a b i k : ℝ} (hi : 0 ≤ i) (hik : i ≤ k) (hk : k < b)
    (hba : b ≤ a) :
    -(a - b) / (b - k) ≤ Real.log ((b - i) / (a - i)) ∧
      Real.log ((b - i) / (a - i)) ≤ -(a - b) / a := by
  have hb := sub_pos.mpr (hik.trans_lt hk)
  have ha := sub_pos.mpr ((hik.trans_lt hk).trans_le hba)
  have hk' := sub_pos.mpr hk
  have ha' := hi.trans_lt ((hik.trans_lt hk).trans_le hba)
  have hx := div_pos hb ha
  constructor
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos hx)
    rw [inv_div]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hik)]
  · apply (Real.log_le_sub_one_of_pos hx).trans
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hba) hi]

/-- **Logarithm of the avoidance probability.** For integers $0\le k<b\le a$, let $q=\binom
bk/\binom ak$. Then $-k(a-b)/(b-k)\le\log q\le-k(a-b)/a$. This brackets the log probability that a
uniform $k$-subset avoids a fixed set of $a-b$ forbidden objects.

Source: [J. Kahn, *Asymptotics for Shamir's problem*
(Section 1, isolation obstruction)][kahn2023shamir]; the finite log bounds are derived here. -/
lemma log_choose_ratio_bounds {a b k : ℕ} (hk : k < b) (hba : b ≤ a) :
    (k : ℝ) * (-(a - (b : ℝ)) / (b - (k : ℝ))) ≤
        Real.log ((b.choose k : ℝ) / a.choose k) ∧
      Real.log ((b.choose k : ℝ) / a.choose k) ≤ (k : ℝ) * (-(a - (b : ℝ)) / a) := by
  have aux (j : ℕ) (hj : j ≤ k) :
      (j : ℝ) * (-(a - (b : ℝ)) / (b - (k : ℝ))) ≤ Real.log ((b.choose j : ℝ) / a.choose j) ∧
      Real.log ((b.choose j : ℝ) / a.choose j) ≤ (j : ℝ) * (-(a - (b : ℝ)) / a) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ k := Nat.le_of_succ_le hj
      obtain ⟨h₁, h₂⟩ := ih hj'
      obtain ⟨h₃, h₄⟩ := log_step_bounds (a := a) (b := b) (k := k) (Nat.cast_nonneg (α := ℝ) j)
        (by exact_mod_cast hj') (by exact_mod_cast hk) (by exact_mod_cast hba)
      have hbj : (0 : ℝ) < b.choose j := by exact_mod_cast Nat.choose_pos (hj'.trans hk.le)
      have haj : (0 : ℝ) < a.choose j := by
        exact_mod_cast Nat.choose_pos (hj'.trans (hk.le.trans hba))
      have hb' : (0 : ℝ) < b - j := sub_pos.mpr (by exact_mod_cast hj'.trans_lt hk)
      have ha' : (0 : ℝ) < a - j := sub_pos.mpr (by exact_mod_cast (hj'.trans_lt hk).trans_le hba)
      rw [choose_ratio_succ (hj'.trans_lt hk) hba, Real.log_mul (div_pos hbj haj).ne'
        (div_pos hb' ha').ne', Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
      exact ⟨add_le_add h₁ h₃, add_le_add h₂ h₄⟩
  exact aux k le_rfl

/-- **Avoidance with and without replacement.** For $a>0$, $0\le b\le a$ and any natural $j$, one
has $\binom bj/\binom aj\le(b/a)^j$. When $j>a$ the left side is zero by the convention for
division by zero.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 3, Theorem 3.1)][kahn2023shamir]
gives tail bounds for sampling with and without replacement. The finite product comparison above
is derived here. -/
lemma choose_ratio_le_pow {a b : ℕ} (ha : 0 < a) (hb : b ≤ a) (j : ℕ) :
    (b.choose j : ℝ) / a.choose j ≤ ((b : ℝ) / a) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : j < b
    · have hij : (j : ℝ) < a := by exact_mod_cast hj.trans_le hb
      have hb' : (b : ℝ) ≤ a := by exact_mod_cast hb
      have hstep : (b - (j : ℝ)) / (a - (j : ℝ)) ≤ (b : ℝ) / a := by
        rw [div_le_div_iff₀ (sub_pos.mpr hij) (by exact_mod_cast ha)]
        nlinarith [mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α := ℝ) j)]
      rw [choose_ratio_succ hj hb, pow_succ]
      exact mul_le_mul ih hstep (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hj.le))
        (sub_nonneg.mpr hij.le)) (by positivity)
    · rw [Nat.choose_eq_zero_of_lt (by omega : b < j + 1), Nat.cast_zero, zero_div]
      positivity

end

end MathlibExt.Combinatorics.Shamir
