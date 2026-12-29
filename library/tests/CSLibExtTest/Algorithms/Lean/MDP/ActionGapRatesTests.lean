/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ActionGapRates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for action gaps and the loss of greedy policies

* One state, two actions with rewards `1` and `1/2`, `γ = 1/2`: the action gap is `1/2`. With
  `ε = 1/4`, the estimate `Q̂ = 7/4` ties the two actions, the greedy policy taking the worse one
  loses exactly `2 ε / (1 - γ) = 1`, and the bound of the first theorem is attained.
* Two states: from state `0`, two actions with rewards `1` and `1/2` lead to the absorbing state `1`
  with reward `0`; `γ = 1/2`, `ε = 1/4`. The greedy policy taking the worse action loses `1/2` in
  state `0`, and the bounds of both theorems equal `1/2` (with `ν = (1, 0)`, `ρ = (1/2, 1/2)` and
  `C = 1` in the second).
* If no state has an action gap at most `2 ε`, every greedy policy is optimal.
* The classical bound `V* - V^π ≤ 2 ε / (1 - γ)` for action-value estimates follows from the first
  theorem.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ActionGapRates

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex

/-- **No small gap, no loss.** If every suboptimal action is worse than the optimal value by more
than `2 ε`, a policy greedy for an `ε`-accurate estimate is optimal. -/
example {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
    {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Qh : S × A → ℝ} {ε : ℝ}
    (hQ : ∀ s a, |Qh (s, a) - optimalQ M γ hM hγ0 hγ1 (s, a)| ≤ ε) {π : S → A}
    (hπ : ∀ s b, Qh (s, b) ≤ Qh (s, π s))
    (hgap : ∀ x a, optimalQ M γ hM hγ0 hγ1 (x, a) < optimalValue M γ hM hγ0 hγ1 x →
      2 * ε < optimalValue M γ hM hγ0 hγ1 x - optimalQ M γ hM hγ0 hγ1 (x, a)) :
    policyValue M γ hM hγ0 hγ1 π = optimalValue M γ hM hγ0 hγ1 := by
  obtain ⟨h1, h2⟩ := optimalValue_sub_policyValue_le_actionGap hM hγ0 hγ1 hQ hπ
  have hN : (Finset.univ.filter fun x => optimalQ M γ hM hγ0 hγ1 (x, π x) <
      optimalValue M γ hM hγ0 hγ1 x) = ∅ := by
    refine Finset.filter_false_of_mem fun x _ hx => ?_
    have := (h1 x).2.1
    have := hgap x (π x) hx
    linarith
  funext s
  have h := (h2 s).1
  rw [hN, Finset.sum_empty, mul_zero] at h
  have := policyValue_le_optimalValue hM hγ0 hγ1 π s
  linarith

/-- **The classical bound for action-value estimates.** Since the discounted state distribution
has mass `1`, the first theorem contains `V*(s) - V^π(s) ≤ 2 ε / (1 - γ)` for a policy greedy for an
`ε`-accurate estimate of `Q*`. -/
example {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
    {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Qh : S × A → ℝ} {ε : ℝ}
    (hQ : ∀ s a, |Qh (s, a) - optimalQ M γ hM hγ0 hγ1 (s, a)| ≤ ε) {π : S → A}
    (hπ : ∀ s b, Qh (s, b) ≤ Qh (s, π s)) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤ 2 * ε / (1 - γ) := by
  obtain ⟨-, h2⟩ := optimalValue_sub_policyValue_le_actionGap hM hγ0 hγ1 hQ hπ
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hQ s (π s))
  have h1γ : 0 < 1 - γ := by linarith
  have hsum : ∑ x ∈ Finset.univ.filter (fun x => optimalQ M γ hM hγ0 hγ1 (x, π x) <
      optimalValue M γ hM hγ0 hγ1 x),
        visitation (transitionMatrix_mem_rowStochastic hM π) hγ0 hγ1 s x ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
      visitation_nonneg _ hγ0 hγ1 s x).trans (sum_visitation _ hγ0 hγ1 s).le
  calc _ ≤ _ := (h2 s).1
    _ ≤ 2 * ε / (1 - γ) * 1 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := mul_one _

/-! ### One state -/

/-- One state, two actions with rewards `1` (`true`) and `1/2` (`false`). -/
noncomputable def one : MDP (Fin 1) Bool ℝ where
  reward _ a := if a then 1 else 1 / 2
  prob _ _ _ := 1

theorem one_stochastic : one.Stochastic :=
  ⟨fun _ _ _ => by norm_num [one], fun _ _ => by simp [one]⟩

theorem qValue_one (V : Fin 1 → ℝ) (s : Fin 1) (a : Bool) :
    qValue one (1 / 2) V s a = (if a then 1 else 1 / 2) + 1 / 2 * V 0 := by
  simp [qValue, one, Subsingleton.elim _ (0 : Fin 1)]

theorem optimalValue_one :
    optimalValue one (1 / 2) one_stochastic (by norm_num) (by norm_num) = fun _ => 2 := by
  refine (eq_optimalValue_of_bellman_eq one_stochastic (by norm_num) (by norm_num)
    (funext fun s => ?_)).symm
  simp only [bellman]
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => by cases a <;> norm_num [qValue_one]) ?_
  exact le_trans (by norm_num [qValue_one]) (Finset.le_sup' _ (Finset.mem_univ true))

theorem optimalQ_one (p : Fin 1 × Bool) :
    optimalQ one (1 / 2) one_stochastic (by norm_num) (by norm_num) p =
      if p.2 then 2 else 3 / 2 := by
  rw [optimalQ_eq_qValue, optimalValue_one, qValue_one]
  split_ifs <;> norm_num

theorem policyValue_one_false :
    policyValue one (1 / 2) one_stochastic (by norm_num) (by norm_num) (fun _ => false) =
      fun _ => 1 := by
  refine (eq_policyValue_of_policyBellman_eq one_stochastic (by norm_num) (by norm_num) _
    (funext fun s => ?_)).symm
  simp only [policyBellman, qValue_one]
  norm_num

/-- With `ε = 1/4` and `Q̂ = 7/4`, the policy taking `false` is greedy and loses exactly the bound
`2 ε / (1 - γ) ∑_{x ∈ N} d(0, x) = 1` of the first theorem. -/
example : (∀ s a, |(fun _ : Fin 1 × Bool => (7 / 4 : ℝ)) (s, a) -
      optimalQ one (1 / 2) one_stochastic (by norm_num) (by norm_num) (s, a)| ≤ 1 / 4) ∧
    optimalValue one (1 / 2) one_stochastic (by norm_num) (by norm_num) 0 -
        policyValue one (1 / 2) one_stochastic (by norm_num) (by norm_num) (fun _ => false) 0 =
      2 * (1 / 4) / (1 - 1 / 2) * ∑ x ∈ Finset.univ.filter (fun x =>
        optimalQ one (1 / 2) one_stochastic (by norm_num) (by norm_num) (x, false) <
          optimalValue one (1 / 2) one_stochastic (by norm_num) (by norm_num) x),
        visitation (transitionMatrix_mem_rowStochastic one_stochastic (fun _ => false))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) 0 x := by
  refine ⟨fun s a => by rw [optimalQ_one]; cases a <;> norm_num, ?_⟩
  have hN : (Finset.univ.filter fun x =>
      optimalQ one (1 / 2) one_stochastic (by norm_num) (by norm_num) (x, false) <
        optimalValue one (1 / 2) one_stochastic (by norm_num) (by norm_num) x) =
      Finset.univ :=
    Finset.filter_true_of_mem fun x _ => by rw [optimalQ_one, optimalValue_one]; norm_num
  rw [hN, sum_visitation, optimalValue_one, policyValue_one_false]
  norm_num

/-! ### Two states -/

/-- From state `0`, rewards `1` (`true`) and `1/2` (`false`); every action leads to the absorbing
state `1`, with reward `0`. -/
noncomputable def two : MDP (Fin 2) Bool ℝ where
  reward s a := if s = 0 then (if a then 1 else 1 / 2) else 0
  prob _ _ s' := if s' = 1 then 1 else 0

theorem two_stochastic : two.Stochastic :=
  ⟨fun _ _ _ => by simp only [two]; split_ifs <;> norm_num, fun _ _ => by simp [two]⟩

theorem qValue_two (V : Fin 2 → ℝ) (s : Fin 2) (a : Bool) :
    qValue two (1 / 2) V s a = (if s = 0 then (if a then 1 else 1 / 2) else 0) + 1 / 2 * V 1 := by
  simp [qValue, two]

theorem optimalValue_two :
    optimalValue two (1 / 2) two_stochastic (by norm_num) (by norm_num) = ![1, 0] := by
  refine (eq_optimalValue_of_bellman_eq two_stochastic (by norm_num) (by norm_num)
    (funext fun s => ?_)).symm
  simp only [bellman]
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
  · rw [qValue_two]; fin_cases s <;> cases a <;> norm_num
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ true))
    rw [qValue_two]; fin_cases s <;> norm_num

theorem optimalQ_two (p : Fin 2 × Bool) :
    optimalQ two (1 / 2) two_stochastic (by norm_num) (by norm_num) p =
      if p.1 = 0 then (if p.2 then 1 else 1 / 2) else 0 := by
  rw [optimalQ_eq_qValue, optimalValue_two, qValue_two]
  simp

theorem policyValue_two_false :
    policyValue two (1 / 2) two_stochastic (by norm_num) (by norm_num) (fun _ => false) =
      ![1 / 2, 0] := by
  refine (eq_policyValue_of_policyBellman_eq two_stochastic (by norm_num) (by norm_num) _
    (funext fun s => ?_)).symm
  simp only [policyBellman, qValue_two]
  fin_cases s <;> norm_num

/-- The discounted state distribution of the policy from state `0` is `(1/2, 1/2)`. -/
theorem visitation_two (x : Fin 2) :
    visitation (transitionMatrix_mem_rowStochastic two_stochastic (fun _ => false))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) 0 x = 1 / 2 := by
  set hP := transitionMatrix_mem_rowStochastic two_stochastic (fun _ => false)
  have hm : ![(1 : ℝ), 0] = mrpValue (transitionMatrix two (fun _ => false)) hP
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (Pi.single 0 1) := by
    refine eq_mrpValue hP _ _ fun s => ?_
    fin_cases s <;> simp [transitionMatrix, two]
  have h0 := sum_visitation_mul hP (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (Pi.single 0 1) 0
  rw [← hm] at h0
  simp only [Fin.sum_univ_two] at h0
  have hs := sum_visitation hP (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) 0
  simp only [Fin.sum_univ_two] at hs
  have hv0 : visitation hP (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) 0 0 = 1 / 2 := by
    simp at h0
    linarith
  fin_cases x
  · exact hv0
  · simp only [Fin.mk_one, Fin.isValue]
    linarith

/-- The policy taking `false` loses `1/2` in state `0`; with `ε = 1/4`, the bound of the first
theorem, `2 ε / (1 - γ) ∑_{x ∈ N} d(0, x)`, is `1/2`, and that of the second theorem, with
`ν = (1, 0)`, `ρ = (1/2, 1/2)` and `C = 1`, is `1/2` as well: both are attained. -/
example :
    let Vs := optimalValue two (1 / 2) two_stochastic (by norm_num) (by norm_num)
    let Qs := optimalQ two (1 / 2) two_stochastic (by norm_num) (by norm_num)
    let Vπ := policyValue two (1 / 2) two_stochastic (by norm_num) (by norm_num) (fun _ => false)
    let d := visitation (transitionMatrix_mem_rowStochastic two_stochastic (fun _ => false))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    Vs 0 - Vπ 0 = 1 / 2 ∧
    2 * (1 / 4) / (1 - 1 / 2) * ∑ x ∈ Finset.univ.filter (fun x => Qs (x, false) < Vs x),
      d 0 x = 1 / 2 ∧
    (∀ x, ∑ s, ![(1 : ℝ), 0] s * d s x ≤ 1 * ![(1 / 2 : ℝ), 1 / 2] x) ∧
    ∑ s, ![(1 : ℝ), 0] s * (Vs s - Vπ s) = 1 / 2 ∧
    2 * (1 / 4) * 1 / (1 - 1 / 2) * ∑ x ∈ Finset.univ.filter (fun x =>
      ∃ a, 0 < Vs x - Qs (x, a) ∧ Vs x - Qs (x, a) ≤ 2 * (1 / 4)), ![(1 / 2 : ℝ), 1 / 2] x =
      1 / 2 := by
  intro Vs Qs Vπ d
  have hVs : Vs = ![1, 0] := optimalValue_two
  have hQs : ∀ p, Qs p = if p.1 = 0 then (if p.2 then 1 else 1 / 2) else 0 := optimalQ_two
  have hVπ : Vπ = ![1 / 2, 0] := policyValue_two_false
  have hd : ∀ x, d 0 x = 1 / 2 := visitation_two
  have hN : (Finset.univ.filter fun x => Qs (x, false) < Vs x) = {0} := by
    ext x; fin_cases x <;> norm_num [hQs, hVs]
  have hG : (Finset.univ.filter fun x =>
      ∃ a, 0 < Vs x - Qs (x, a) ∧ Vs x - Qs (x, a) ≤ 2 * (1 / 4)) = {0} := by
    ext x
    fin_cases x
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hQs, hVs]
      exact iff_of_true ⟨false, by norm_num⟩ rfl
    · simp [hQs, hVs]
  refine ⟨by rw [hVs, hVπ]; norm_num, ?_, fun x => ?_, ?_, ?_⟩
  · rw [hN, Finset.sum_singleton, hd]; norm_num
  · simp only [Fin.sum_univ_two, hd]
    fin_cases x <;> simp
  · simp only [Fin.sum_univ_two, hVs, hVπ]; norm_num
  · rw [hG, Finset.sum_singleton]; norm_num

end CSLibExtTest.Algorithms.Lean.MDP.ActionGapRates
