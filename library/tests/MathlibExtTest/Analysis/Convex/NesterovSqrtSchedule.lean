/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.NesterovSqrtSchedule
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Mul

/-!
# Tests for Nesterov's square-root schedule

Use an explicit real quadratic with a step smaller than the inverse of its exact
smoothness constant, so the first nonzero momentum changes a later gradient iterate.
-/

namespace MathlibExtTest.NesterovSqrtSchedule

open MathlibExt.Analysis.Convex.AcceleratedGradient

private noncomputable def weight : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 + √(1 + 4 * weight k ^ 2)) / 2

private noncomputable def run (step : ℝ → ℝ) (a : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (a, a)
  | k + 2 =>
    let (x, y) := run step a (k + 1)
    let y' := step x
    let γ := (1 - weight (k + 1)) / weight (k + 2)
    ((1 - γ) * y' + γ * y, y')

private noncomputable def quad (s : ℝ) : ℝ := (1 / 2 : ℝ) * s ^ 2
private noncomputable def halfStep (s : ℝ) : ℝ := s / 2

private lemma weight_one : weight 1 = 1 := by norm_num [weight]

private lemma weight_two : weight 2 = (1 + √5) / 2 := by
  rw [weight, weight_one]
  norm_num

private lemma weight_three : weight 3 = (1 + √(7 + 2 * √5)) / 2 := by
  rw [weight, weight_two]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  congr 3
  nlinarith only [hs]

private lemma run_two : run halfStep 4 2 = (2, 2) := by
  unfold run
  norm_num [run, halfStep, weight_one]

private lemma run_three : run halfStep 4 3 = (1 + (1 - √5) / (1 + √(7 + 2 * √5)), 1) := by
  have hden : 1 + √(7 + 2 * √5) ≠ 0 := by positivity
  unfold run
  rw [run_two, weight_two, weight_three]
  norm_num [halfStep]
  field_simp
  ring

private lemma y_four : (run halfStep 4 4).2 = (1 + (1 - √5) / (1 + √(7 + 2 * √5))) / 2 := by
  unfold run
  rw [run_three]
  rfl

-- At t = 1 the gap is 8 (not the gap of the first gradient step), and the bound is 64.
example : quad (run halfStep 4 1).2 - quad 0 = 8 ∧ (8 : ℝ) ≤ 2 * 2 * ‖(4 : ℝ)‖ ^ 2 / 1 ^ 2 := by
  norm_num [run, quad, Real.norm_eq_abs]

-- The first momentum is zero: x₂ = y₂ = 2. The gap is 2 and the bound is 16.
example : quad (run halfStep 4 2).2 - quad 0 = 2 ∧ (2 : ℝ) ≤ 2 * 2 * ‖(4 : ℝ)‖ ^ 2 / 2 ^ 2 := by
  rw [run_two]
  norm_num [quad, Real.norm_eq_abs]

-- At t = 3 the momentum has changed x₃ but not y₃ = 1. It first changes the reported y at t = 4.
-- In particular, y₄ is strictly below the unaccelerated value 1/2.
example : (run halfStep 4 3).2 = 1 ∧ (run halfStep 4 4).2 < 1 / 2 := by
  rw [run_three, y_four]
  refine ⟨rfl, ?_⟩
  have hs : 1 < √(5 : ℝ) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hγ : (1 - √5) / (1 + √(7 + 2 * √5)) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith only [hγ]

example : quad (run halfStep 4 4).2 - quad 0 ≤ 2 * 2 * ‖(4 : ℝ)‖ ^ 2 / 4 ^ 2 := by
  rw [y_four]
  have hs : 1 < √(5 : ℝ) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hs' : √(5 : ℝ) ≤ √(7 + 2 * √5) :=
    Real.sqrt_le_sqrt (by nlinarith only [Real.sqrt_nonneg (5 : ℝ)])
  have hden : 0 < 1 + √(7 + 2 * √5) := by positivity
  set γ : ℝ := (1 - √5) / (1 + √(7 + 2 * √5))
  have hγ : -1 ≤ γ := (le_div_iff₀ hden).2 (by linarith only [hs'])
  have hγ' : γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hs]) hden.le
  norm_num [quad, Real.norm_eq_abs]
  nlinarith only [hγ, hγ', mul_nonneg (sub_nonneg.mpr hγ') (by linarith : 0 ≤ 1 + γ)]

-- A quadratic run started at its minimizer never leaves it.
example (k : ℕ) : run halfStep 0 (k + 1) = (0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, ih]; simp [halfStep]

-- A constant objective has the identity step: the run stays at any starting point.
example (a : ℝ) (k : ℕ) : run id a (k + 1) = (a, a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, ih]; simp only [id_eq, Prod.mk.injEq, and_true]; ring

-- Public API client: the explicit quadratic run satisfies the hypotheses at every step.
example (a : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    quad (run halfStep a t).2 - quad 0 ≤ 2 * 2 * ‖a - 0‖ ^ 2 / (t : ℝ) ^ 2 := by
  have hgrad (s : ℝ) : HasGradientAt quad s s := by
    apply HasDerivAt.hasGradientAt'
    convert (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ) using 1
    · funext p
      rfl
    · norm_num
      ring
  have hc : ConvexOn ℝ Set.univ quad := by
    change ConvexOn ℝ Set.univ (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2)
    have h := ((by decide : Even (2 : ℕ)).convexOn_pow (𝕜 := ℝ)).smul
      (c := (1 / 2 : ℝ)) (by norm_num)
    simpa only [smul_eq_mul] using h
  have hLip : LipschitzWith ⟨2, by norm_num⟩ (gradient quad) := by
    rw [gradient_eq hgrad]
    exact LipschitzWith.id.weaken (by change (1 : ℝ) ≤ 2; norm_num)
  have hmin : IsMinOn quad Set.univ (0 : ℝ) := by
    intro s _
    have h : 0 ≤ (1 / 2 : ℝ) * s ^ 2 := by positivity
    simpa [quad] using h
  refine nesterov_sqrt_schedule_rate (β := 2) two_pos hc (fun s => (hgrad s).differentiableAt)
    hLip hmin (l := weight) rfl (fun _ => rfl) (x := fun k => (run halfStep a k).1)
    (y := fun k => (run halfStep a k).2) rfl ?_ ?_ ht
  · intro k hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_eq_add_one, run, halfStep, (hgrad _).gradient, smul_eq_mul]
    ring
  · intro k hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_eq_add_one, run, smul_eq_mul]

end MathlibExtTest.NesterovSqrtSchedule
