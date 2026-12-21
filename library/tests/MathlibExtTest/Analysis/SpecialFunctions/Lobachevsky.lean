/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Lobachevsky

open Real

namespace MathlibExtTest.Analysis.SpecialFunctions.Lobachevsky

/-! Special values and symmetries. -/

example : lobachevsky (-π) = 0 := by rw [lobachevsky_neg, lobachevsky_pi, neg_zero]

example : lobachevsky (3 * π) = 0 := by exact_mod_cast lobachevsky_int_mul_pi 3

example (θ : ℝ) : lobachevsky (θ + 2 * π) = lobachevsky θ := by
  rw [show θ + 2 * π = θ + π + π by ring, lobachevsky_add_pi, lobachevsky_add_pi]

example : lobachevsky (2 * π / 3) = -lobachevsky (π / 3) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, lobachevsky_pi_sub]

/-- The duplication formula at `π/6`. -/
example : lobachevsky (π / 3) = 2 * lobachevsky (π / 6) - 2 * lobachevsky (π / 3) := by
  have h := lobachevsky_two_mul (π / 6)
  rwa [show 2 * (π / 6) = π / 3 by ring, show π / 2 - π / 6 = π / 3 by ring] at h

/-- The multiplication formula for `n = 3`. -/
example (θ : ℝ) : lobachevsky (3 * θ) =
    3 * (lobachevsky θ + lobachevsky (θ + π / 3) + lobachevsky (θ + 2 * π / 3)) := by
  have h := lobachevsky_nat_mul (n := 3) (by norm_num) θ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, zero_mul, zero_div, add_zero, zero_add, one_mul] at h
  rw [h, show (2 : ℝ) * π / 3 = 2 * π / 3 from rfl]

/-- The derivative vanishes at `π/6`, where `2 sin θ = 1`. -/
example : HasDerivAt lobachevsky 0 (π / 6) := by
  have h := hasDerivAt_lobachevsky (θ := π / 6) (by rw [sin_pi_div_six]; norm_num)
  rwa [sin_pi_div_six, show (2 : ℝ) * (1 / 2) = 1 by norm_num, abs_one, log_one,
    neg_zero] at h

example : 0 < lobachevsky (π / 6) ∧ 0 < lobachevsky (π / 3) :=
  ⟨lobachevsky_pi_div_six_pos, lobachevsky_pi_div_three_pos⟩

example : lobachevsky (π / 3) ≤ lobachevsky (π / 6) :=
  antitoneOn_lobachevsky ⟨le_rfl, by linarith [pi_pos]⟩ ⟨by linarith [pi_pos],
    by linarith [pi_pos]⟩ (by linarith [pi_pos])

/-! The Fourier series. -/

example : HasSum (fun n : ℕ ↦ sin (2 * (n + 1) * (π / 6)) / (n + 1) ^ 2 / 2)
    (lobachevsky (π / 6)) :=
  hasSum_lobachevsky (π / 6)

/-! Sums over angles of a triangle. -/

/-- The right isosceles angles `π/2, π/4, π/4` give a strictly smaller sum than the
equilateral ones. -/
example : lobachevsky (π / 2) + lobachevsky (π / 4) + lobachevsky (π / 4) <
    3 * lobachevsky (π / 3) := by
  have hpi := pi_pos
  have hle := lobachevsky_add_lobachevsky_add_lobachevsky_le (α := π / 2) (β := π / 4)
    (γ := π / 4) (by positivity) (by positivity) (by positivity) (by ring)
  refine lt_of_le_of_ne hle fun h ↦ ?_
  have := ((lobachevsky_add_lobachevsky_add_lobachevsky_eq_iff (by positivity) (by positivity)
    (by positivity) (by ring)).1 h).1
  linarith

example : 3 * lobachevsky (π / 3) ∈ {v | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧
    α + β + γ = π ∧ v = lobachevsky α + lobachevsky β + lobachevsky γ} := by
  rw [setOf_lobachevsky_add_lobachevsky_add_lobachevsky_eq_Ioc]
  exact ⟨by linarith [lobachevsky_pi_div_three_pos], le_rfl⟩

/-! The integral, the product formula and the characterization by the derivative. -/

example : ∫ t in (0 : ℝ)..π / 2, log |2 * sin t| = -lobachevsky (π / 2) := by
  rw [integral_log_abs_two_mul_sin, lobachevsky_zero, zero_sub]

example (t : ℝ) : |2 * sin (2 * t)| = |2 * sin t| * |2 * sin (t + π / 2)| := by
  have h := abs_two_mul_sin_nat_mul (n := 2) two_ne_zero t
  simpa [Finset.prod_range_succ] using h

/-- Periodicity on `[0, π]` recovered from the characterization by the derivative. -/
example {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) : lobachevsky (θ + π) = lobachevsky θ := by
  refine eq_lobachevsky_of_hasDerivAt (G := fun θ ↦ lobachevsky (θ + π)) (by simp)
    (by fun_prop) (fun t ht ↦ ?_) h0 h1
  have hs : sin (t + π) ≠ 0 := by
    rw [sin_add_pi]; exact neg_ne_zero.2 (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  have h := (hasDerivAt_lobachevsky hs).comp_add_const t π
  simpa [sin_add_pi] using h

example : lobachevsky (π / 12) ≤ lobachevsky (π / 6) := by
  have hpi := pi_pos
  exact monotoneOn_lobachevsky ⟨by positivity, by linarith⟩ ⟨by positivity, le_rfl⟩
    (by linarith)

example : lobachevsky (π / 12) < lobachevsky (π / 6) := by
  have hpi := pi_pos
  exact strictMonoOn_lobachevsky ⟨by positivity, by linarith⟩ ⟨by positivity, le_rfl⟩
    (by linarith)

example : 0 ≤ lobachevsky (π / 4) := by
  have hpi := pi_pos
  exact lobachevsky_nonneg (by positivity) (by linarith)

example : 0 < lobachevsky (π / 2) + lobachevsky (π / 3) + lobachevsky (π / 6) := by
  have hpi := pi_pos
  exact lobachevsky_add_lobachevsky_add_lobachevsky_pos (by positivity) (by positivity)
    (by positivity) (by ring)

example (θ : ℝ) : lobachevsky θ =
    MathlibExt.Analysis.Ramanujan.Part1Ch9.Entry13Bernoulligen.chapter9Clausen 2 (2 * θ) / 2 :=
  lobachevsky_eq_chapter9Clausen θ

end MathlibExtTest.Analysis.SpecialFunctions.Lobachevsky
