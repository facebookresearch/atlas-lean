/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.FDivergenceRegularizedPolicy
import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The f-divergence-regularized optimal policy: examples

On the two responses `true` and `false`, with the uniform reference `(1/2, 1/2)` and the reward
`1` at `true` and `0` at `false`:

* for the χ² divergence with `β = 1/8`, the normalizer `λ = 3/4` gives the unique maximizer
  `(1, 0)`, which vanishes at `false`: the optimum is sparse;
* for the reversed divergence with `β = 4/3`, the normalizer `λ = 2` gives the unique maximizer
  `(2/3, 1/3)` among the distributions charging both responses.

For `f(t) = t log t`, the general theorem, with the supporting lines of `t log t`, recovers main's
tilted policy `KLRegularizedReward.optimalPolicy` as the unique maximizer at every prompt where the
reference charges every response, as `KLRegularizedReward.optimalPolicy_spec` states over all
distributions.
-/

namespace CSLibExtTest.MachineLearning.FDivergenceRegularizedPolicy

open MathlibExt.InformationTheory.FDivergence Cslib.MachineLearning.FDivergenceRegularized

/-- The uniform reference on `Bool`. -/
noncomputable def q : Bool → ℝ := fun _ => 1 / 2

/-- The reward `1` at `true` and `0` at `false`. -/
def r : Bool → ℝ := fun b => if b then 1 else 0

theorem q_pos (b : Bool) : 0 < q b := by norm_num [q]

theorem q_sum : ∑ b, q b = 1 := by norm_num [q]

/-! ### The χ² divergence: a sparse optimum -/

theorem chiSq_normalizer :
    ∑ b, q b * max 0 (1 + (r b - 3 / 4) / (2 * (1 / 8))) = 1 := by
  norm_num [q, r]

/-- The maximizer vanishes at `false`, whose reward `0` is at most `λ - 2β = 1/2`. -/
example : q false * max 0 (1 + (r false - 3 / 4) / (2 * (1 / 8))) = 0 :=
  ((sum_mul_sub_fDiv_sq_sub_one_le (by norm_num : (0 : ℝ) < 1 / 8) q_pos q_sum).2 (3 / 4)
    chiSq_normalizer).1 false |>.2 (by norm_num [r])

/-- The maximizer is the point mass at `true`. -/
example : (fun b => q b * max 0 (1 + (r b - 3 / 4) / (2 * (1 / 8)))) =
    fun b => if b then 1 else 0 := by
  funext b
  cases b <;> norm_num [q, r]

/-- The uniform distribution does no better than the maximizer, and only the maximizer attains
its value. -/
example : ∑ b, q b * r b - 1 / 8 * fDiv (fun t => (t - 1) ^ 2) q q ≤
    ∑ b, q b * max 0 (1 + (r b - 3 / 4) / (2 * (1 / 8))) * r b -
      1 / 8 * fDiv (fun t => (t - 1) ^ 2)
        (fun b => q b * max 0 (1 + (r b - 3 / 4) / (2 * (1 / 8)))) q :=
  (((sum_mul_sub_fDiv_sq_sub_one_le (by norm_num : (0 : ℝ) < 1 / 8) q_pos q_sum).2 (3 / 4)
    chiSq_normalizer).2 q (fun b => (q_pos b).le) q_sum).1

/-- A distribution attaining the value of the χ² maximizer is the point mass at `true`. -/
example (π : Bool → ℝ) (hπ : ∀ b, 0 ≤ π b) (hπ1 : ∑ b, π b = 1)
    (h : ∑ b, π b * r b - 1 / 8 * fDiv (fun t => (t - 1) ^ 2) π q =
      ∑ b, q b * max 0 (1 + (r b - 3 / 4) / (2 * (1 / 8))) * r b -
        1 / 8 * fDiv (fun t => (t - 1) ^ 2)
          (fun b => q b * max 0 (1 + (r b - 3 / 4) / (2 * (1 / 8)))) q) :
    π true = 1 := by
  have hπ' := (((sum_mul_sub_fDiv_sq_sub_one_le (by norm_num : (0 : ℝ) < 1 / 8) q_pos
    q_sum).2 (3 / 4) chiSq_normalizer).2 π hπ hπ1).2 h
  rw [hπ']
  norm_num [q, r]

/-! ### The reversed divergence -/

theorem negLog_normalizer : ∑ b, q b * (4 / 3 / (2 - r b)) = 1 := by
  norm_num [q, r]

/-- The maximizer is `(2/3, 1/3)`. -/
example : (fun b => q b * (4 / 3 / (2 - r b))) = fun b => if b then 2 / 3 else 1 / 3 := by
  funext b
  cases b <;> norm_num [q, r]

/-- No distribution charging both responses does better than `(2/3, 1/3)`, and only
`(2/3, 1/3)` attains its value. -/
example (π : Bool → ℝ) (hπ : ∀ b, 0 < π b) (hπ1 : ∑ b, π b = 1) :
    (∑ b, π b * r b - 4 / 3 * fDiv (fun t => -Real.log t) π q ≤
      ∑ b, q b * (4 / 3 / (2 - r b)) * r b -
        4 / 3 * fDiv (fun t => -Real.log t) (fun b => q b * (4 / 3 / (2 - r b))) q) ∧
    (∑ b, π b * r b - 4 / 3 * fDiv (fun t => -Real.log t) π q =
      ∑ b, q b * (4 / 3 / (2 - r b)) * r b -
        4 / 3 * fDiv (fun t => -Real.log t) (fun b => q b * (4 / 3 / (2 - r b))) q →
      π = fun b => q b * (4 / 3 / (2 - r b))) :=
  (sum_mul_sub_fDiv_neg_log_le (by norm_num : (0 : ℝ) < 4 / 3) q_pos q_sum).2 2
    (fun b => by cases b <;> norm_num [r]) negLog_normalizer π hπ hπ1

/-! ### The Kullback–Leibler divergence: a check against main -/

-- Supporting lines of `t ↦ t log t` on `[0, ∞)`: at `t > 0` the slope is `log t + 1`.
theorem mul_log_add_le {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    t * Real.log t + (Real.log t + 1) * (s - t) ≤ s * Real.log s := by
  have e : t * Real.log t + (Real.log t + 1) * (s - t) = s * Real.log t + s - t := by ring
  rw [e]
  rcases hs.eq_or_lt with rfl | hs
  · simp only [zero_mul, zero_add, zero_sub, Real.log_zero, mul_zero]
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos ht hs)
    rw [Real.log_div ht.ne' hs.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h hs.le
    rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hs.ne'] at h2
    linarith

open Cslib.MachineLearning.KLRegularizedReward in
/-- The general theorem, with `f(t) = t log t`, recovers main's tilted policy as the unique
maximizer of the KL-regularized reward at a prompt where the reference charges every response. -/
theorem sum_mul_sub_fDiv_mul_log_le {X Y : Type*} [Fintype Y] (r : X × Y → ℝ)
    (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) (x : X) (href : ∀ y, πref x y ≠ 0) {π : Y → ℝ}
    (hπ : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) :
    (∑ y, π y * r (x, y) - β * fDiv (fun t => t * Real.log t) π (fun y => (πref x y).toReal) ≤
      ∑ y, (optimalPolicy r πref β x y).toReal * r (x, y) -
        β * fDiv (fun t => t * Real.log t) (fun y => (optimalPolicy r πref β x y).toReal)
          (fun y => (πref x y).toReal)) ∧
    (∑ y, π y * r (x, y) - β * fDiv (fun t => t * Real.log t) π (fun y => (πref x y).toReal) =
      ∑ y, (optimalPolicy r πref β x y).toReal * r (x, y) -
        β * fDiv (fun t => t * Real.log t) (fun y => (optimalPolicy r πref β x y).toReal)
          (fun y => (πref x y).toReal) →
      π = fun y => (optimalPolicy r πref β x y).toReal) := by
  have hq : ∀ y, 0 < (πref x y).toReal := fun y =>
    ENNReal.toReal_pos (href y) ((πref x).apply_ne_top y)
  simp only [optimalPolicy_toReal, mul_div_assoc]
  set Z := partitionFunction r πref β x with hZdef
  have hZ : 0 < Z := partitionFunction_pos r πref β x
  have h1 : ∑ y, (πref x y).toReal * (Real.exp (r (x, y) / β) / Z) = 1 := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, hZdef]
    exact div_self hZ.ne'
  have H := sum_mul_sub_fDiv_le (f := fun t => t * Real.log t) (D := Set.Ici 0)
    (r := fun y => r (x, y)) (c := β * (Real.log Z - 1)) hβ hq
    (fun y => (div_pos (Real.exp_pos _) hZ).le) h1 (fun y s hs => ?_)
    (fun y => div_nonneg (hπ y) (hq y).le) hπ1
  · exact ⟨H.1, H.2 Real.strictConvexOn_mul_log⟩
  have hu : (r (x, y) - β * (Real.log Z - 1)) / β =
      Real.log (Real.exp (r (x, y) / β) / Z) + 1 := by
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    field_simp
    ring
  simp only [hu]
  exact mul_log_add_le (div_pos (Real.exp_pos _) hZ) hs

end CSLibExtTest.MachineLearning.FDivergenceRegularizedPolicy
