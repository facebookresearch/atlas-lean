/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.QLambdaSlowTargets

/-!
# Tests for Q(λ) control with slowly changing target policies

* Exact constants: for `γ = 1/2`, `λ = 1` and `ε = 9/10`, the condition `λεγ < 1 - γ` holds
  (`9/20 < 1/2`), `η = 9/10` and `r₀ = (1 - η) / (73/4) = 2/365`.
* Full steps with the averages of the past greedy policies as targets (`a_k = 1`,
  `b_k = 1/(k+1)`) converge for every `λ ∈ [0, 1]` and `ε ≥ 0` with `λεγ < 1 - γ`; then
  `k π_k = G_0 + ⋯ + G_{k-1}`.
* One step on a process with one state and two actions with rewards `0` (`false`) and
  `1` (`true`), `γ = 1/2`, `λ = 1`: `Q* = (1, 2)`; the target `π_0` plays `false`, so
  `Q^{π_0} = (0, 1)`; the behavior `μ_0 = (3/4, 1/4)` is at distance `ε = 1/2` from it, so
  `η = 1/2` and `r₀ = 2/73`. From `Q_0 = 0` the correction is `D_0 = (1/4, 5/4)` and the full step
  gives `Q_1 = (1/4, 5/4)`. With `G_0` playing `true` and `b_0 = r₀ = 2/73`, the new target has
  `Q^{π_1} = (2/73, 75/73)`. The errors go from `v_0 = 1`, `e_0 = 1` to `v_1 = 71/73`,
  `e_1 = 65/292`, and `v_1 + e_1/8 = 2337/2336 ≤ (1 - b_0/4)(v_0 + e_0/8) = 2610/2336`.
-/

open Finset Matrix Filter Topology Cslib.Algorithms.Lean.MarkovDecision
  Cslib.Algorithms.Lean.MarkovDecision.Simplex
  Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy
  Cslib.Algorithms.Lean.MarkovDecision.QLambdaSlowTargets

namespace CSLibExtTest.Algorithms.Lean.MDP.QLambdaSlowTargets

/-- Exact constants for `γ = 1/2`, `λ = 1` and `ε = 9/10`: `η = 9/10` and `r₀ = 2/365`. -/
example : (1 : ℝ) * (9 / 10) * (1 / 2) < 1 - 1 / 2 ∧
    (1 / 2 : ℝ) * (1 - 1 + 1 * (9 / 10)) / (1 - 1 * (1 / 2)) = 9 / 10 ∧
    (1 - 9 / 10 : ℝ) / (4 * (1 / 2) / (1 - 1 / 2) ^ 3 + 2 * (1 / 2) / (1 - 1 / 2) +
      (1 - 1 / 2) / 2) = 2 / 365 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Full steps with the averages of the past greedy policies as targets converge to the optimal
action value, for every `λ ∈ [0, 1]` and `ε ≥ 0` with `λ ε γ < 1 - γ` (item 4 with `β = 0`). -/
example {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
    (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {lam ε : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (hε0 : 0 ≤ ε) (hε : lam * ε * γ < 1 - γ)
    {π μ G : ℕ → StochasticPolicy S A} {Q D : ℕ → S × A → ℝ}
    (hμ : ∀ k s, ∑ c, |(μ k).prob s c - (π k).prob s c| ≤ ε)
    (hD : ∀ k p, D k p = stochQBellman M γ (π k) (Q k) p - Q k p +
      lam * γ * (stateActionKernel M (μ k) *ᵥ D k) p)
    (hQ : ∀ k p, Q (k + 1) p = Q k p + D k p)
    (hG : ∀ k s, ∑ c, (G k).prob s c * Q k (s, c) = qMax (Q k) s)
    (hπ : ∀ k s c, (π (k + 1)).prob s c =
      (1 - 1 / ((k : ℝ) + 1)) * (π k).prob s c + 1 / ((k : ℝ) + 1) * (G k).prob s c) :
    Tendsto Q atTop (𝓝 (optimalQ M γ hM hγ0 hγ1)) ∧
      Tendsto (fun k => Function.uncurry (stochQValue hM hγ0 hγ1 (π k))) atTop
        (𝓝 (optimalQ M γ hM hγ0 hγ1)) := by
  have hb : ∀ k : ℕ, 0 ≤ 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  exact (qLambda_slow_targets hM hγ0 hγ1 hlam0 hlam1 hε0 hε (a := fun _ => 1)
    (b := fun k => 1 / ((k : ℝ) + 1)) (α := fun _ _ => 1) hμ hD
    (fun _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => ⟨le_rfl, le_rfl⟩)
    (fun k p => by rw [hQ, one_mul]) hG hb hπ).2.2.2 0 (by norm_num) (fun _ => rfl)
    (fun k => by simp)

/-- With `b_k = 1/(k+1)` the target is the average of the past greedy policies:
`k π_k = G_0 + ⋯ + G_{k-1}`. -/
example {S A : Type*} [Fintype A] {π G : ℕ → StochasticPolicy S A}
    (hπ : ∀ k s c, (π (k + 1)).prob s c =
      (1 - 1 / ((k : ℝ) + 1)) * (π k).prob s c + 1 / ((k : ℝ) + 1) * (G k).prob s c)
    (k : ℕ) (s : S) (c : A) : (k : ℝ) * (π k).prob s c = ∑ i ∈ range k, (G i).prob s c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← ih, hπ k s c]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    push_cast
    field_simp
    ring

/-! ### One step on a process with one state -/

/-- One state, two actions with rewards `0` (`false`) and `1` (`true`). -/
noncomputable def M1 : MDP Unit Bool ℝ := ⟨fun _ b => if b then 1 else 0, fun _ _ _ => 1⟩

theorem M1_stochastic : M1.Stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [M1]⟩

/-- The target `π_0` and the greedy policy `G_0`. -/
noncomputable def π0 : StochasticPolicy Unit Bool := ofDet fun _ => false

/-- The greedy policy `G_0`, playing `true`. -/
noncomputable def G0 : StochasticPolicy Unit Bool := ofDet fun _ => true

/-- The behavior `μ_0 = (3/4, 1/4)`. -/
noncomputable def μ0 : StochasticPolicy Unit Bool := mix (1 / 4) (by norm_num) (by norm_num) π0 G0

/-- The new target `π_1 = (1 - b_0) π_0 + b_0 G_0` with `b_0 = 2/73`. -/
noncomputable def π1 : StochasticPolicy Unit Bool :=
  mix (2 / 73) (by norm_num) (by norm_num) π0 G0

theorem π0_prob (b : Bool) : π0.prob () b = if b then 0 else 1 := by
  cases b <;> simp [π0, ofDet_prob]

theorem G0_prob (b : Bool) : G0.prob () b = if b then 1 else 0 := by
  cases b <;> simp [G0, ofDet_prob]

theorem μ0_prob (b : Bool) : μ0.prob () b = if b then 1 / 4 else 3 / 4 := by
  cases b <;> norm_num [μ0, mix_prob, π0_prob, G0_prob]

theorem π1_prob (b : Bool) : π1.prob () b = if b then 2 / 73 else 71 / 73 := by
  cases b <;> norm_num [π1, mix_prob, π0_prob, G0_prob]

theorem optimalQ_M1 : optimalQ M1 (1 / 2) M1_stochastic (by norm_num) (by norm_num) =
    fun p => if p.2 then 2 else 1 := by
  refine (eq_optimalQ_of_qBellman_eq M1_stochastic (by norm_num) (by norm_num)
    (funext fun p => ?_)).symm
  obtain ⟨u, b⟩ := p
  rw [qBellman_apply]
  have hmax : univ.sup' univ_nonempty (fun c : Bool => (fun p : Unit × Bool =>
      if p.2 then (2 : ℝ) else 1) ((), c)) = 2 :=
    le_antisymm (sup'_le _ _ fun c _ => by cases c <;> norm_num)
      (le_sup' (fun c : Bool => (fun p : Unit × Bool => if p.2 then (2 : ℝ) else 1) ((), c))
        (mem_univ true))
  simp only [M1, Fintype.univ_unit, sum_singleton, one_mul, hmax]
  cases b <;> norm_num

-- `T^σ Q` on the process with one state.
private lemma stochQBellman_M1 (σ : StochasticPolicy Unit Bool) (Q : Unit × Bool → ℝ)
    (p : Unit × Bool) : stochQBellman M1 (1 / 2) σ Q p =
      (if p.2 then 1 else 0) + 1 / 2 * (σ.prob () true * Q ((), true) +
        σ.prob () false * Q ((), false)) := by
  obtain ⟨u, b⟩ := p
  rw [stochQBellman_apply]
  simp [qValue, M1, StochasticPolicy.expect]

theorem stochQValue_π0 : Function.uncurry (stochQValue M1_stochastic (γ := 1 / 2) (by norm_num)
    (by norm_num) π0) = fun p => if p.2 then 1 else 0 := by
  refine ((stochQBellman_eq_self_iff M1_stochastic _ _ π0 _).1 (funext fun p => ?_)).symm
  rw [stochQBellman_M1, π0_prob, π0_prob]
  norm_num

theorem stochQValue_π1 : Function.uncurry (stochQValue M1_stochastic (γ := 1 / 2) (by norm_num)
    (by norm_num) π1) = fun p => if p.2 then 75 / 73 else 2 / 73 := by
  refine ((stochQBellman_eq_self_iff M1_stochastic _ _ π1 _).1 (funext fun p => ?_)).symm
  rw [stochQBellman_M1, π1_prob, π1_prob]
  obtain ⟨u, b⟩ := p
  cases b <;> norm_num

/-- The behavior is at distance `1/2` from the target, the correction from `Q_0 = 0` is
`D_0 = (1/4, 5/4)`, and `G_0` is greedy for `Q_0`. -/
example : ∑ c, |μ0.prob () c - π0.prob () c| ≤ 1 / 2 ∧
    (∀ p : Unit × Bool, (if p.2 then (5 / 4 : ℝ) else 1 / 4) =
      stochQBellman M1 (1 / 2) π0 0 p - 0 + 1 * (1 / 2) *
        (stateActionKernel M1 μ0 *ᵥ fun q : Unit × Bool => if q.2 then 5 / 4 else 1 / 4) p) ∧
    ∑ c, G0.prob () c * (0 : Unit × Bool → ℝ) ((), c) = qMax (0 : Unit × Bool → ℝ) () := by
  refine ⟨?_, fun p => ?_, ?_⟩
  · simp only [Fintype.sum_bool, μ0_prob, π0_prob]
    norm_num [abs_of_pos, abs_of_neg]
  · rw [stochQBellman_M1, (stateActionKernel_mulVec_apply M1 μ0 _ p.1 p.2).2]
    simp only [M1, Fintype.univ_unit, sum_singleton, one_mul, StochasticPolicy.expect,
      Fintype.sum_bool, μ0_prob, π0_prob]
    obtain ⟨u, b⟩ := p
    cases b <;> norm_num
  · have h : qMax (0 : Unit × Bool → ℝ) () = 0 :=
      le_antisymm (sup'_le _ _ fun _ _ => le_rfl) (le_sup' (fun _ => (0 : ℝ)) (mem_univ true))
    simp [h]

/-- The errors before and after the step: `v_0 = e_0 = 1`, `v_1 = 71/73` and `e_1 = 65/292`,
and the weighted error decreases by at least the factor `1 - b_0 (1 - γ)/2 = 145/146`. -/
example : (∀ p, optimalQ M1 (1 / 2) M1_stochastic (by norm_num) (by norm_num) p -
      Function.uncurry (stochQValue M1_stochastic (γ := 1 / 2) (by norm_num) (by norm_num) π0) p
        ≤ 1) ∧
    dist (0 : Unit × Bool → ℝ)
      (Function.uncurry (stochQValue M1_stochastic (γ := 1 / 2) (by norm_num) (by norm_num) π0))
        = 1 ∧
    (∀ p, optimalQ M1 (1 / 2) M1_stochastic (by norm_num) (by norm_num) p -
      Function.uncurry (stochQValue M1_stochastic (γ := 1 / 2) (by norm_num) (by norm_num) π1) p
        = 71 / 73) ∧
    dist (fun q : Unit × Bool => if q.2 then (5 / 4 : ℝ) else 1 / 4)
      (Function.uncurry (stochQValue M1_stochastic (γ := 1 / 2) (by norm_num) (by norm_num) π1))
        = 65 / 292 ∧
    (71 / 73 : ℝ) + (1 - 1 / 2) ^ 2 / 2 * (65 / 292) ≤
      (1 - 2 / 73 * (1 - 1 / 2) / 2) * (1 + (1 - 1 / 2) ^ 2 / 2 * 1) := by
  rw [optimalQ_M1, stochQValue_π0, stochQValue_π1]
  refine ⟨fun p => ?_, ?_, fun p => ?_, ?_, by norm_num⟩
  · obtain ⟨u, b⟩ := p
    cases b <;> norm_num
  · apply le_antisymm
    · refine (dist_pi_le_iff (by norm_num)).2 fun p => ?_
      obtain ⟨u, b⟩ := p
      cases b <;> norm_num [Real.dist_eq]
    · have h := dist_le_pi_dist (0 : Unit × Bool → ℝ)
        (fun p : Unit × Bool => if p.2 then (1 : ℝ) else 0) ((), true)
      refine le_trans ?_ h
      norm_num [Real.dist_eq]
  · obtain ⟨u, b⟩ := p
    cases b <;> norm_num
  · apply le_antisymm
    · refine (dist_pi_le_iff (by norm_num)).2 fun p => ?_
      obtain ⟨u, b⟩ := p
      cases b <;> norm_num [Real.dist_eq, abs_of_pos]
    · have h := dist_le_pi_dist (fun q : Unit × Bool => if q.2 then (5 / 4 : ℝ) else 1 / 4)
        (fun p : Unit × Bool => if p.2 then (75 / 73 : ℝ) else 2 / 73) ((), true)
      refine le_trans ?_ h
      norm_num [Real.dist_eq, abs_of_pos]

end CSLibExtTest.Algorithms.Lean.MDP.QLambdaSlowTargets
