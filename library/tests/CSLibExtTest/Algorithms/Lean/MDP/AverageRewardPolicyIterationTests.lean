/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.AverageRewardPolicyIteration
import Mathlib.Tactic

/-!
# Tests for average-reward policy iteration

* Two states and two actions, with reward `1` in state `1`; action `0` moves to a uniformly random
  state and action `1` moves to state `1`. From the policy that always plays `0` (gain `1/2`, bias
  `(-1/2, 1/2)`) one improvement step reaches the policy that always plays `1` (gain `1`, bias
  `(-1, 0)`), at which policy iteration stops: the optimal average reward is `1`.
* The gain stays equal and only the bias improves: every action moves to state `1`, which pays `1`;
  in state `0` action `0` pays `0` and action `1` pays `1`. From the policy playing `0` (gain `1`,
  bias `(-1, 0)`) the improvement plays `1` in the transient state `0` and keeps `0` in state `1`,
  where both actions are greedy: the gain stays `1` and the bias rises to `(0, 0)`.
-/

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.AverageRewardPolicyIterationTests

-- `qValue` against the maximum over two actions.
private theorem qValue_eq_bellman {M : MDP (Fin 2) (Fin 2) ℝ} {V : Fin 2 → ℝ} {s a : Fin 2}
    (h : ∀ b, qValue M 1 V s b ≤ qValue M 1 V s a) : qValue M 1 V s a = bellman M 1 V s :=
  le_antisymm (le_sup' _ (mem_univ a)) (sup'_le _ _ fun b _ => h b)

private theorem lt_bellman {M : MDP (Fin 2) (Fin 2) ℝ} {V : Fin 2 → ℝ} {s a b : Fin 2}
    (h : qValue M 1 V s a < qValue M 1 V s b) : qValue M 1 V s a ≠ bellman M 1 V s :=
  fun he => (he ▸ h).not_ge (le_sup' _ (mem_univ b))

private theorem fin2 (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-! ### One improvement step raises the gain from `1/2` to `1` -/

-- Reward `1` in state `1`; action `0` moves uniformly, action `1` moves to state `1`.
private noncomputable def mdp1 : MDP (Fin 2) (Fin 2) ℝ where
  reward s _ := if s = 1 then 1 else 0
  prob _ a y := if a = 0 then 1 / 2 else if y = 1 then 1 else 0

private theorem mdp1_stochastic : mdp1.Stochastic := by
  refine ⟨fun s a y => ?_, fun s a => ?_⟩
  · simp only [mdp1]
    split_ifs <;> norm_num
  · rcases fin2 a with rfl | rfl <;> simp [mdp1]

-- Every policy has a single stationary distribution: the balance equation at state `0`
-- and the total mass determine it.
private theorem mdp1_unichain (μ : Fin 2 → Fin 2) (d d' : Fin 2 → ℝ) (_ : ∀ x, 0 ≤ d x)
    (hd1 : ∑ x, d x = 1) (hd : ∀ y, ∑ x, d x * mdp1.prob x (μ x) y = d y) (_ : ∀ x, 0 ≤ d' x)
    (hd1' : ∑ x, d' x = 1) (hd' : ∀ y, ∑ x, d' x * mdp1.prob x (μ x) y = d' y) : d = d' := by
  have e := hd 0
  have e' := hd' 0
  simp only [Fin.sum_univ_two] at hd1 hd1' e e'
  funext y
  rcases fin2 (μ 0) with h0 | h0 <;> rcases fin2 (μ 1) with h1 | h1 <;>
    simp [mdp1, h0, h1] at e e' <;> fin_cases y <;> simp <;> linarith

private def μ1 : ℕ → Fin 2 → Fin 2 := fun k _ => if k = 0 then 0 else 1
private noncomputable def g1 : ℕ → ℝ := fun k => if k = 0 then 1 / 2 else 1
private noncomputable def h1 : ℕ → Fin 2 → ℝ := fun k =>
  if k = 0 then ![-1 / 2, 1 / 2] else ![-1, 0]

-- Policy iteration from the policy that always plays `0`: one step, then optimal with gain `1`.
example : (∀ k, g1 k ≤ g1 (k + 1)) ∧ optimalGain mdp1 mdp1_stochastic = 1 ∧
    ∀ s₀, upperGain mdp1 mdp1_stochastic (HistoryPolicy.ofStationary fun _ => 1) s₀ = 1 := by
  obtain ⟨hmono, K, -, hK, hlater, -, hopt, hgain⟩ :=
    average_reward_policy_iteration mdp1_stochastic mdp1_unichain μ1 g1 h1
      (fun k s => by
        rcases k with _ | k <;> fin_cases s <;> simp [μ1, g1, h1, mdp1, Fin.sum_univ_two] <;>
          norm_num)
      (fun k d _ hd1 hd => by
        have e := hd 0
        simp only [Fin.sum_univ_two] at hd1 e ⊢
        rcases k with _ | k <;> simp [μ1, h1, mdp1] at e ⊢ <;> linarith)
      (fun k s => qValue_eq_bellman fun b => by
        rcases k with _ | k <;> fin_cases s <;> fin_cases b <;>
          simp [μ1, h1, mdp1, qValue, Fin.sum_univ_two] <;> norm_num)
      (fun k s hs => by
        rcases k with _ | k
        · refine absurd hs (lt_bellman (b := 1) ?_)
          fin_cases s <;> simp [μ1, h1, mdp1, qValue, Fin.sum_univ_two] <;> norm_num
        · simp [μ1])
  -- the policy changes at the first step, so the final index is `1` or more
  have hK1 : K ≠ 0 := by
    rintro rfl
    have := congrFun (hlater 1 (by omega)) 0
    simp [μ1] at this
  have hμK : μ1 K = fun _ => 1 := funext fun _ => by simp [μ1, hK1]
  have hgK : g1 K = 1 := by simp [g1, hK1]
  refine ⟨fun k => (hmono k).1, hgK ▸ hopt.symm, fun s₀ => ?_⟩
  rw [← hμK, hgain s₀, ← hopt, hgK]

/-! ### Equal gains, better bias in a transient state -/

-- Every action moves to state `1`, which pays `1`; in state `0` action `1` pays `1`.
private def mdp2 : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := if s = 1 then 1 else if a = 1 then 1 else 0
  prob _ _ y := if y = 1 then 1 else 0

private theorem mdp2_stochastic : mdp2.Stochastic :=
  ⟨fun _ _ y => by simp only [mdp2]; split_ifs <;> norm_num,
    fun _ _ => by simp [mdp2]⟩

-- Every policy has the single stationary distribution concentrated on state `1`.
private theorem mdp2_unichain (μ : Fin 2 → Fin 2) (d d' : Fin 2 → ℝ) (_ : ∀ x, 0 ≤ d x)
    (hd1 : ∑ x, d x = 1) (hd : ∀ y, ∑ x, d x * mdp2.prob x (μ x) y = d y) (_ : ∀ x, 0 ≤ d' x)
    (hd1' : ∑ x, d' x = 1) (hd' : ∀ y, ∑ x, d' x * mdp2.prob x (μ x) y = d' y) : d = d' := by
  have e := hd 0
  have e' := hd' 0
  simp only [Fin.sum_univ_two] at hd1 hd1' e e'
  simp [mdp2] at e e'
  funext y
  fin_cases y <;> simp <;> linarith

-- From the policy playing `0` everywhere, the improvement plays `1` in state `0` and keeps `0` in
-- state `1` by the tie rule; the gain stays `1` and the bias rises from `(-1, 0)` to `(0, 0)`.
example : ∃ μ' : Fin 2 → Fin 2, μ' = ![1, 0] ∧
    (∀ s, qValue mdp2 1 ![-1, 0] s (μ' s) = bellman mdp2 1 ![-1, 0] s) ∧
    (∀ s, qValue mdp2 1 ![-1, 0] s 0 = bellman mdp2 1 ![-1, 0] s → μ' s = 0) ∧
    (1 : ℝ) ≤ 1 ∧ (![-1, 0] : Fin 2 → ℝ) ≤ ![0, 0] ∧ (![-1, 0] : Fin 2 → ℝ) ≠ ![0, 0] := by
  have hgr : ∀ s, qValue mdp2 1 ![-1, 0] s ((![1, 0] : Fin 2 → Fin 2) s) =
      bellman mdp2 1 ![-1, 0] s := fun s =>
    qValue_eq_bellman fun b => by
      fin_cases s <;> fin_cases b <;> simp [mdp2, qValue]
  have htie : ∀ s, qValue mdp2 1 ![-1, 0] s 0 = bellman mdp2 1 ![-1, 0] s →
      (![1, 0] : Fin 2 → Fin 2) s = 0 := by
    intro s hs
    fin_cases s
    · exact absurd hs (lt_bellman (b := 1) (by simp [mdp2, qValue]))
    · simp
  have hstat : ∀ (μ : Fin 2 → Fin 2) (d : Fin 2 → ℝ), (∀ x, 0 ≤ d x) → ∑ x, d x = 1 →
      (∀ y, ∑ x, d x * mdp2.prob x (μ x) y = d y) → d 0 = 0 ∧ d 1 = 1 := fun μ d _ hd1 hd => by
    have e := hd 0
    simp only [Fin.sum_univ_two] at hd1 e
    simp [mdp2] at e
    exact ⟨e.symm, by linarith⟩
  obtain ⟨-, himp⟩ := average_reward_policy_improvement mdp2_stochastic mdp2_unichain
  obtain ⟨h1, h2, -⟩ := himp (fun _ => 0) ![1, 0] 1 1 ![-1, 0] ![0, 0]
    (fun s => by fin_cases s <;> simp [mdp2])
    (fun d hd0 hd1 hd => by
      obtain ⟨e0, e1⟩ := hstat _ d hd0 hd1 hd
      simp [Fin.sum_univ_two, e0])
    hgr htie
    (fun s => by fin_cases s <;> simp [mdp2])
    (fun d hd0 hd1 hd => by simp [Fin.sum_univ_two])
  refine ⟨![1, 0], rfl, hgr, htie, h1, h2 rfl, fun h => ?_⟩
  have := congrFun h 0
  simp at this

end Cslib.Algorithms.Lean.MarkovDecision.AverageRewardPolicyIterationTests
