/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.LaggedGradientDescent
import MathlibExt.Algebra.AffineRecurrenceConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Filter Topology
open MathlibExt.Dynamics.LaggedGradientDescent

namespace MathlibExtTest.Dynamics.LaggedGradientDescent

/-! ## Critic rate `α = 1`, actor speed `b = 1/4`: the double root `1/2` -/

-- At `α = 1` and `b = 1/4` the rate is `1/2`, the least value `1 - α/2`.
theorem rate_quarter : laggedRate 1 (1 / 4) = 1 / 2 := by
  norm_num [laggedRate]

-- The run from `(1, 0)` is `θ_k = (1 + k)/2^k`, `q_k = 2k/2^k`.
theorem run_quarter :
    IsLaggedRun 1 (1 / 4) (fun k ↦ (1 + k) / 2 ^ k) (fun k ↦ 2 * k / 2 ^ k) := by
  intro k
  constructor <;> (push_cast; field_simp; ring)

-- The bound at the rate `3/4 > 1/2`.
example : ∃ C, ∀ k : ℕ, max |(1 + k : ℝ) / 2 ^ k| |2 * k / 2 ^ k| ≤ C * (3 / 4) ^ k :=
  (laggedRun_rate one_pos (by norm_num) (1 / 4)).1 _ _ run_quarter (3 / 4)
    (by rw [rate_quarter]; norm_num)

-- The rate itself does not give a bound: no `C` has `max(|θ_k|, |q_k|) ≤ C (1/2)^k` for every
-- `k`.
example : ¬ ∃ C, ∀ k : ℕ, max |(1 + k : ℝ) / 2 ^ k| |2 * k / 2 ^ k| ≤ C * (1 / 2) ^ k := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h := (le_abs_self _).trans ((le_max_left _ _).trans (hC n))
  rw [one_div_pow, mul_one_div, div_le_div_iff_of_pos_right (by positivity)] at h
  linarith

-- Equality in the lower bound of the rate at `b = α/4`.
example : laggedRate 1 (1 / 4) = 1 - 1 / 2 :=
  ((laggedRun_rate one_pos (by norm_num) (1 / 4)).2.2.2).mpr (by norm_num)

-- At `b = α/4` some run keeps both coordinates nonnegative.
example : ∃ θ q : ℕ → ℝ, IsLaggedRun 1 (1 / 4) θ q ∧ (θ 0, q 0) ≠ 0 ∧
    ∀ k, 0 ≤ θ k ∧ 0 ≤ q k :=
  (laggedRun_sign one_pos).1 (by norm_num) (by norm_num)

/-! ## Critic rate `α = 1`, actor speed `b = 1`: a cycle of length six -/

-- One step of the recursion at `α = 1` and `b = 1`.
def cycleStep (x : ℝ × ℝ) : ℝ × ℝ := (x.1 - 1 * x.2, x.2 + 1 * (x.1 - x.2))

-- The orbit of `(1, 0)` is a run.
theorem cycle_run : IsLaggedRun 1 1 (fun k ↦ (cycleStep^[k] (1, 0)).1)
    (fun k ↦ (cycleStep^[k] (1, 0)).2) := by
  intro k
  refine ⟨?_, ?_⟩ <;> simp only [Function.iterate_succ_apply', cycleStep]

-- Six steps return to `(1, 0)`.
theorem cycle_six : cycleStep^[6] (1, 0) = (1, 0) := by
  norm_num [cycleStep, Function.iterate_succ_apply']

-- The orbit returns to `(1, 0)` at every multiple of six.
theorem cycle_mul (n : ℕ) : cycleStep^[6 * n] (1, 0) = (1, 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, Function.iterate_add_apply, cycle_six, ih]

-- The actor does not converge to `0`.
example : ¬ Tendsto (fun k ↦ (cycleStep^[k] (1, 0)).1) atTop (𝓝 0) := by
  intro h
  have h6 : Tendsto (fun n : ℕ ↦ (cycleStep^[6 * n] (1, 0)).1) atTop (𝓝 0) :=
    h.comp (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_left 6 hab)
      fun c ↦ ⟨c, by omega⟩)
  simp only [cycle_mul] at h6
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h6)

-- At `b = 1` not every run converges to `(0, 0)`.
example : ¬ ∀ θ q : ℕ → ℝ, IsLaggedRun 1 1 θ q →
    Tendsto θ atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0) := by
  rw [tendsto_laggedRun_iff one_pos (by norm_num) 1]
  norm_num

-- At `b = 1 > α/4` the actor of the cycle crosses the minimizer: `θ_3 = -1`.
example : (cycleStep^[3] (1, 0)).1 = -1 := by
  norm_num [cycleStep, Function.iterate_succ_apply']

-- And it is negative for infinitely many `k`.
example : ∃ᶠ k in atTop, (cycleStep^[k] (1, 0)).1 < 0 :=
  ((laggedRun_sign one_pos).2 (by norm_num) _ _ cycle_run (by simp)).1

/-! ## The lag halves the admissible speed -/

-- At `b = 1/2 < 1` every run with `α = 1` converges to `(0, 0)`.
example : ∀ θ q : ℕ → ℝ, IsLaggedRun 1 (1 / 2) θ q →
    Tendsto θ atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0) :=
  (tendsto_laggedRun_iff one_pos (by norm_num) (1 / 2)).mpr (by norm_num)

-- At `b = 3/2` the actor with the exact gradient, `θ_{k+1} = θ_k + b (0 - θ_k)`, converges.
example (θ : ℕ → ℝ) (h : ∀ k, θ (k + 1) = θ k + 3 / 2 * (0 - θ k)) :
    Tendsto θ atTop (𝓝 0) :=
  MathlibExt.AffineRecurrence.errorCorrection_tendsto (3 / 2) 0 h (by norm_num) (by norm_num)

-- At `b = 3/2` not every run with the lagging critic `α = 1` converges to `(0, 0)`.
example : ¬ ∀ θ q : ℕ → ℝ, IsLaggedRun 1 (3 / 2) θ q →
    Tendsto θ atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0) := by
  rw [tendsto_laggedRun_iff one_pos (by norm_num) (3 / 2)]
  norm_num

-- At `b = 2` the actor with the exact gradient does not converge to `0` from a nonzero start.
example (θ : ℕ → ℝ) (h : ∀ k, θ (k + 1) = θ k + 2 * (0 - θ k)) (h0 : θ 0 ≠ 0) :
    ¬ Tendsto θ atTop (𝓝 0) := by
  rw [MathlibExt.AffineRecurrence.errorCorrection_tendsto_iff_of_ne 2 0 h h0]
  norm_num

/-! ## Critic rate `α = 2`, actor speed `b = 1/2`: the rate `0` -/

-- At `α = 2` and `b = 1/2`, the rate is `0`.
example : laggedRate 2 (1 / 2) = 0 := by
  norm_num [laggedRate]

-- At `α = 2` and `b = 1/2`, every run vanishes from the second step on.
example (θ q : ℕ → ℝ) (h : IsLaggedRun 2 (1 / 2) θ q) : θ 2 = 0 ∧ q 2 = 0 := by
  obtain ⟨h1, h2⟩ := h 1
  obtain ⟨h3, h4⟩ := h 0
  rw [h1, h2, h3, h4]
  constructor <;> ring

/-! ## Actor speed `b = 0`: the actor does not move -/

-- For `b = 0` and `0 < α ≤ 2`, the rate is `1`.
example : laggedRate 1 0 = 1 := by
  norm_num [laggedRate]

-- At `b = 0` the constant pair `(1, 1)` is a run.
example : IsLaggedRun 1 0 (fun _ ↦ 1) (fun _ ↦ 1) := fun _ ↦ by norm_num

-- At `b = 0` not every run converges to `(0, 0)`.
example : ¬ ∀ θ q : ℕ → ℝ, IsLaggedRun 1 0 θ q →
    Tendsto θ atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0) := by
  rw [tendsto_laggedRun_iff one_pos (by norm_num) 0]
  norm_num

/-! ## Critic rate `α = 3` above `2`: the rate formula fails -/

-- At `α = 3` and `b = 0` the formula gives `1`.
example : laggedRate 3 0 = 1 := by
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [laggedRate, h9]

-- At `α = 3` and `b = 0` the pair `θ_k = 0`, `q_k = (-2)^k` is a run.
theorem run_three : IsLaggedRun 3 0 (fun _ ↦ 0) (fun k ↦ (-2) ^ k) := by
  intro k
  dsimp only
  constructor
  · ring
  · rw [pow_succ]
    ring

-- It has no bound `C (3/2)^k`, so the first rate bound can fail without `α ≤ 2`.
example : ¬ ∃ C, ∀ k : ℕ, max |(fun _ : ℕ ↦ (0 : ℝ)) k| |(fun k : ℕ ↦ (-2 : ℝ) ^ k) k| ≤
    C * (3 / 2) ^ k := by
  rintro ⟨C, hC⟩
  have hlim : Tendsto (fun k : ℕ ↦ ((4 : ℝ) / 3) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨k, hk⟩ := (hlim.eventually_gt_atTop C).exists
  have h := (le_max_right _ _).trans (hC k)
  simp only [abs_pow, abs_neg, abs_two] at h
  have e : (2 : ℝ) ^ k = (4 / 3) ^ k * (3 / 2) ^ k := by
    rw [← mul_pow]
    norm_num
  rw [e] at h
  have := le_of_mul_le_mul_right h (by positivity)
  linarith

end MathlibExtTest.Dynamics.LaggedGradientDescent
