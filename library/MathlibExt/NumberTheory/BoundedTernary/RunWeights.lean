/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.WidthPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A strict loss for runs of ones

There is an exponent `1/2 < σ < 1` such that for every cylinder, `R ≥ 0` and run
length `j ≤ 11`, the sum over the first `m > 0` children of their updated weights
times their relative widths to the power `σ` is at most the parent weight minus
`1/4`. The run length increases only for a one when the parent width times `R`
is at most one.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.BoundedTernary.Cylinder

open Real Finset

variable (M : Cylinder) (R : ℝ) (j k : ℕ)

/-- Count the consecutive ones starting at widths at most `1/R` (for `R > 0`).
A digit other than one or a parent above that threshold resets the count. -/
noncomputable def advance : ℕ :=
  if k = 0 ∧ M.width * R ≤ 1 then j + 1 else 0

/-- The coefficient of the width power at run length `j`. -/
noncomputable def weight : ℝ :=
  10000000 * (1 + 2 * (M.width * R)) - 4 ^ j

/-- Through eleven ones, the weight is nonnegative for nonnegative `R`. -/
theorem weight_nonneg (hr : 0 ≤ R) (hj : j ≤ 11) : 0 ≤ M.weight R j := by
  have h : (4 : ℝ) ^ j ≤ 4 ^ 11 := pow_le_pow_right₀ (by norm_num) hj
  unfold weight
  linarith [mul_nonneg M.width_pos.le hr]

private lemma first_ratio {σ : ℝ} (hσ : σ ≤ 1) :
    1 / 3 ≤ M.ratio 0 ^ σ := by
  have h : 0 < M.ratio 0 := div_pos (M.child 0).width_pos M.width_pos
  have h₁ : M.ratio 0 ≤ 1 := (div_le_one M.width_pos).mpr
    ((M.half_width 0).trans (half_le_self M.width_pos.le))
  have h₂ : 1 / 3 ≤ M.ratio 0 := (le_div_iff₀ M.width_pos).mpr (by linarith [M.first_width])
  exact h₂.trans ((rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_ge h h₁ hσ))

private noncomputable def discount : ℝ :=
  if M.width * R ≤ 1 then 4 ^ (j + 1) else 0

private lemma child_weight (hr : 0 ≤ R) :
    (M.child k).weight R (M.advance R j k) ≤
      10000000 * (1 + M.width * R) - (if k = 0 then M.discount R j else 0) := by
  have h := mul_le_mul_of_nonneg_right (M.half_width k) hr
  unfold weight advance discount
  by_cases hk : k = 0
  · subst k
    simp only [true_and, ↓reduceIte]
    split <;> linarith
  · simp only [hk, false_and, ↓reduceIte, pow_zero]
    linarith

private lemma saving {σ : ℝ} (hσ : σ ≤ 1) (hr : 0 ≤ R) (hj : j ≤ 11) :
    10000000 * (1 + M.width * R) * (1 + 1 / 1000000000) -
      M.discount R j * M.ratio 0 ^ σ + 1/4 ≤ M.weight R j := by
  have h := mul_nonneg M.width_pos.le hr
  unfold weight discount
  split
  · rw [pow_succ]
    have hp : 1 ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    linarith [mul_le_mul_of_nonneg_left (M.first_ratio hσ) (by positivity : 0 ≤ (4 : ℝ) ^ j)]
  · have hp : (4 : ℝ) ^ j ≤ 4 ^ 11 := pow_le_pow_right₀ (by norm_num) hj
    linarith

/-- For some fixed `1/2 < σ < 1`, the sum over any positive initial number of children
of the new weight times the `σ`-power of the width ratio is at most the old weight
minus `1/4`. This holds for `R ≥ 0` and every run length through eleven. -/
theorem exists_weight_exponent :
    ∃ σ : ℝ, 1 / 2 < σ ∧ σ < 1 ∧ ∀ (M : Cylinder) (R : ℝ) (j m : ℕ),
      0 ≤ R → j ≤ 11 → 0 < m →
      (∑ k ∈ range m, (M.child k).weight R (M.advance R j k) * M.ratio k ^ σ) + 1/4 ≤
        M.weight R j := by
  obtain ⟨σ, hs, hu, h⟩ := exists_exponent (by norm_num : (0 : ℝ) < 1 / 1000000000)
  refine ⟨σ, hs, hu, fun M R j m hr hj hm => ?_⟩
  have h₁ (k) : 0 ≤ M.ratio k ^ σ :=
    rpow_nonneg (div_pos (M.child k).width_pos M.width_pos).le _
  apply le_trans _ (M.saving R j hu.le hr hj)
  apply add_le_add_left
  refine (sum_le_sum (s := range m) fun k _ =>
    mul_le_mul_of_nonneg_right (M.child_weight R j k hr) (h₁ k)).trans ?_
  simp only [sub_mul, ite_mul, zero_mul, sum_sub_distrib, ← mul_sum, sum_ite_eq',
    mem_range, hm, ↓reduceIte]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (h M m)
    (by have := M.width_pos; positivity)) _

end MathlibExt.NumberTheory.BoundedTernary.Cylinder
