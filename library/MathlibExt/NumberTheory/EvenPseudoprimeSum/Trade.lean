/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Separating the prime and order terms

Use a reciprocal eleventh power for the part to be summed by
Chebyshev's estimate. For the remaining part use the reciprocal
order through 768 and a faster decay thereafter.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Real

/-- Allowance for the contribution of an order `l` in the pointwise
bound. The first branch is used through 768. -/
def errorTerm (l : ℕ) : ℝ :=
  if l ≤ 768 then 1 / (l : ℝ) else 1536 * √1536 / (4 * (l : ℝ) ^ 2 * √l)

/-- The allowance for each natural order is nonnegative. -/
theorem error_nonneg (l : ℕ) : 0 ≤ errorTerm l := by
  unfold errorTerm
  split <;> positivity

private theorem cap (u : ℝ) (hu : 0 ≤ u) : (1 - u ^ 2) * u ^ 3 ≤ 1 / 4 := by
  have h : u ^ 2 * (1 - u ^ 2) ≤ 1 / 4 := by nlinarith [sq_nonneg (u ^ 2 - 1 / 2)]
  by_cases hh : u ≤ 1
  · nlinarith [mul_le_mul_of_nonneg_left h hu]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 1 - u ^ 2 ≤ 0 by nlinarith)
      (show 0 ≤ u ^ 3 by positivity)]

/-- Separate the reciprocal weight for `t ≥ 1` and a positive
order `l` into a term depending only on `t` and an order allowance. -/
theorem trade {t : ℝ} {l : ℕ} (ht : 1 ≤ t) (hl : 0 < l) :
    1 / (t ^ 7 * l : ℝ) ≤ 1 / (1536 * t ^ 11) + errorTerm l := by
  have ht' : 0 < t := by linarith
  have hd : 0 < (l : ℝ) := by exact_mod_cast hl
  unfold errorTerm
  split
  · have e : 1 / (t ^ 7 * l : ℝ) ≤ 1 / (l : ℝ) := by
      gcongr
      exact le_mul_of_one_le_left hd.le (one_le_pow₀ ht)
    exact e.trans (le_add_of_nonneg_left (by positivity))
  · let u := √l / (√1536 * t ^ 2)
    have h : 4 * ((1 - u ^ 2) * u ^ 3) ≤ t := by linarith [cap u (by unfold u; positivity)]
    have h₂ : u ^ 2 = l / (1536 * t ^ 4) := by
      unfold u
      rw [div_pow, mul_pow, sq_sqrt hd.le, sq_sqrt (by norm_num : (0 : ℝ) ≤ 1536)]
      ring
    rw [show u ^ 3 = u ^ 2 * u by ring, h₂] at h
    unfold u at h
    field_simp at h ⊢
    nlinarith [sq_sqrt hd.le]

/-- For any `p ≥ 262144` and `l > 0`, bound `coefficient p / (p * l)`
by a sum of two terms with a common logarithmic factor. -/
theorem pointwise {p l : ℕ} (hp : 262144 ≤ p) (hl : 0 < l) :
    coefficient p / ((p : ℝ) * l) ≤
      0.72 * ((log p / scale p ^ 11) / (262144 * 1536) + log p * errorTerm l / 262144) := by
  have ht := one_le_scale hp
  have ht' : 0 < scale p := by linarith
  have hp' : 0 < p := by omega
  have he : (p : ℝ) = 262144 * scale p ^ 8 := by rw [scale_pow]; ring
  calc
    _ ≤ 0.72 * log p * scale p / ((p : ℝ) * l) :=
      div_le_div_of_nonneg_right (coefficient_long hp) (by positivity)
    _ = 0.72 * log p / 262144 * (1 / (scale p ^ 7 * l)) := by
      conv_lhs => arg 2; lhs; rw [he]
      field_simp
    _ ≤ 0.72 * log p / 262144 * (1 / (1536 * scale p ^ 11) + errorTerm l) := by
      exact mul_le_mul_of_nonneg_left (trade ht hl)
        (div_nonneg (mul_nonneg (by norm_num) (log_natCast_nonneg _)) (by norm_num))
    _ = _ := by field_simp

end MathlibExt.NumberTheory.EvenPseudoprimeSum
