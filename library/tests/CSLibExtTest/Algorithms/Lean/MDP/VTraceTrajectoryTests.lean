/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.VTraceTrajectory
public import CSLibExtTest.Algorithms.Lean.MDP.VTraceOperatorTests

/-!
# Tests for the V-trace operator as an expectation along the infinite trajectory

One state, two actions, the target policy `π₀` that always takes the first action and the uniform
behaviour policy `μ₀`, as in `VTraceOperatorTests`.

* Off-policy with traces, with rewards `1, 0`, `γ = 1/2`, `ρ̄ = 3/2`, `c̄ = 1/2` and `V = 0`:
  - along the trajectory that always takes the first action, the term at time `t` is
    `(1/2)^t (1/2)^t (3/2)`, and the series sums to `2`;
  - along the trajectory that always takes the second action, `ρ_0 = c_0 = 0` and every term
    is `0`;
  - the expectation of the series is `6/7`, the value of `VTrace.operator`.
* On-policy, with rewards `1`, `ρ̄ = c̄ = 1`, `γ = 1/2` and `V = 0`, the expectation is `2`.
* Negative control for the almost sure convergence: with `γ = 3/4` and `ρ̄ = c̄ = 2`, the series
  along the trajectory that always takes the first action has the terms `2 (3/2)^t` and
  diverges. That trajectory has probability `0`, as it lies in the null set of
  `ae_summable_trajectoryTerm`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.VTraceTrajectoryTests

open Filter MeasureTheory Topology
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (StochasticPolicy)
open Cslib.Algorithms.Lean.MarkovDecision.VTrace
open Cslib.Algorithms.Lean.MarkovDecision.VTraceTests
open Cslib.Algorithms.Lean.MarkovDecision.VTraceOperatorTests

/-- The trajectory that always takes the first action. -/
def ω₀ : ℕ → Unit × Fin 2 := fun _ => ((), 0)

/-- The trajectory that always takes the second action. -/
def ω₁ : ℕ → Unit × Fin 2 := fun _ => ((), 1)

lemma truncatedRatio_first (c : ℝ) : truncatedRatio c π₀ μ₀ () 0 = min c 2 := by
  simp only [truncatedRatio, π₀_prob, μ₀_prob]
  norm_num

lemma traceProduct_ω₀ (c : ℝ) (t : ℕ) :
    traceProduct c π₀ μ₀ t (History.ofTrajectory ω₀ t) = (min c 2) ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change traceProduct c π₀ μ₀ t (History.ofTrajectory ω₀ t) *
      truncatedRatio c π₀ μ₀ (History.last t (History.ofTrajectory ω₀ t)) 0 = _
    rw [ih, truncatedRatio_first, pow_succ]

lemma trajectoryTerm_ω₀ (P : Parameters) (t : ℕ) :
    trajectoryTerm P mdp₁ π₀ μ₀ (fun _ => 0) t ω₀ =
      P.discount ^ t * ((min P.cBar 2) ^ t * min P.rhoBar 2) := by
  simp only [trajectoryTerm, term, traceProduct_ω₀]
  change P.discount ^ t * ((min P.cBar 2) ^ t * truncatedRatio P.rhoBar π₀ μ₀ () 0 *
    (mdp₁.reward () 0 + P.discount * 0 - 0)) = _
  rw [truncatedRatio_first]
  simp [mdp₁]

-- Along the trajectory that always takes the first action, the series sums to `2`.
example : ∑' t, trajectoryTerm P₃ mdp₁ π₀ μ₀ (fun _ => 0) t ω₀ = 2 := by
  have h : ∀ t, trajectoryTerm P₃ mdp₁ π₀ μ₀ (fun _ => 0) t ω₀ = 3 / 2 * (1 / 4 : ℝ) ^ t := by
    intro t
    rw [trajectoryTerm_ω₀]
    simp only [P₃]
    rw [show min (1 / 2 : ℝ) 2 = 1 / 2 by norm_num, show min (3 / 2 : ℝ) 2 = 3 / 2 by norm_num,
      show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow]
    ring
  simp only [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)]
  norm_num

-- Along the trajectory that always takes the second action, every term is `0`.
example (t : ℕ) : trajectoryTerm P₃ mdp₁ π₀ μ₀ (fun _ => 0) t ω₁ = 0 := by
  have hr : truncatedRatio P₃.rhoBar π₀ μ₀ () 1 = 0 := by
    norm_num [truncatedRatio, π₀_prob, μ₀_prob, P₃]
  have hc : truncatedRatio P₃.cBar π₀ μ₀ () 1 = 0 := by
    norm_num [truncatedRatio, π₀_prob, μ₀_prob, P₃]
  cases t with
  | zero =>
    change P₃.discount ^ 0 * (1 * truncatedRatio P₃.rhoBar π₀ μ₀ () 1 * _) = 0
    rw [hr]
    ring
  | succ t =>
    have hT : traceProduct P₃.cBar π₀ μ₀ (t + 1) (History.ofTrajectory ω₁ (t + 1)) = 0 := by
      change traceProduct P₃.cBar π₀ μ₀ t (History.ofTrajectory ω₁ t) *
        truncatedRatio P₃.cBar π₀ μ₀ (History.last t (History.ofTrajectory ω₁ t)) 1 = 0
      rw [hc, mul_zero]
    simp only [trajectoryTerm, term, hT, zero_mul, mul_zero]

-- The expectation of the series is `6/7`, the value of `VTrace.operator`.
example : trajectoryOperator P₃ mdp₁ mdp₁_stochastic π₀ μ₀ (fun _ => 0) () = 6 / 7 := by
  rw [trajectoryOperator_eq_operator]
  exact operator_off_policy

-- On-policy, the expectation is `2`.
example : trajectoryOperator P₁ mdpOne mdpOne_stochastic μ₀ μ₀ (fun _ => 0) () = 2 := by
  rw [trajectoryOperator_eq_operator]
  exact operator_mdpOne

/-- `γ = 3/4`, `ρ̄ = c̄ = 2`. -/
noncomputable def Pd : Parameters where
  discount := 3 / 4
  rhoBar := 2
  cBar := 2
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cBar_nonneg := by norm_num
  cBar_le_rhoBar := le_rfl

-- Negative control: the series need not converge along every trajectory. With `γ = 3/4` and
-- `ρ̄ = c̄ = 2`, along the trajectory that always takes the first action the terms are
-- `2 (3/2)^t`, and the series diverges.
theorem not_summable_ω₀ : ¬ Summable fun t => trajectoryTerm Pd mdp₁ π₀ μ₀ (fun _ => 0) t ω₀ := by
  intro hs
  have h : ∀ t, 2 ≤ trajectoryTerm Pd mdp₁ π₀ μ₀ (fun _ => 0) t ω₀ := by
    intro t
    rw [trajectoryTerm_ω₀]
    simp only [Pd, min_self]
    rw [← mul_assoc, ← mul_pow]
    have : (1 : ℝ) ≤ (3 / 4 * 2) ^ t := one_le_pow₀ (by norm_num)
    linarith
  have := ge_of_tendsto' hs.tendsto_atTop_zero h
  norm_num at this

-- That trajectory has probability `0`: it lies in the null set where the series does not
-- converge absolutely (`ae_summable_trajectoryTerm`).
example : HistoryPolicy.trajectoryMeasure mdp₁ mdp₁_stochastic μ₀.toHistoryPolicy () {ω₀} = 0 :=
  measure_mono_null (fun ω hω => by
      rw [Set.mem_singleton_iff] at hω
      subst hω
      exact fun hs => not_summable_ω₀ hs.of_norm)
    (ae_iff.1 (ae_summable_trajectoryTerm Pd mdp₁ mdp₁_stochastic π₀ μ₀ (fun _ => 0) ()))

end Cslib.Algorithms.Lean.MarkovDecision.VTraceTrajectoryTests
