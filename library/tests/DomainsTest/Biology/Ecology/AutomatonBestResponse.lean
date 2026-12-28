/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.AutomatonBestResponse
import Mathlib.Tactic.NormNum

/-! # Tests for `Domains.Biology.Ecology.AutomatonBestResponse`

* the one-state automaton with no accepting state implements always-defect;
* the two-state automaton that remembers the co-player's last action, starts in cooperation and
  accepts after cooperation implements tit-for-tat, the memory-one strategy `(1, 0, 1, 0; 1)`;
* against always-defect with `T, R, P, S = 5, 3, 1, 0` and `δ = 1 / 2`, the optimal value of the
  best-response decision problem is `2` in its one state, so the largest payoff against
  always-defect is `(1 - δ) · 2 = 1 = P`, and always-defect is a Nash equilibrium. -/

namespace DomainsTest.Biology.Ecology.AutomatonBestResponse

open Cslib.Algorithms.Lean.MarkovDecision
open MathlibExt.GameTheory MathlibExt.GameTheory.EvolutionaryGame
open Domains.Biology.Ecology.IteratedGameMeanDistribution
open Domains.Biology.Ecology.IteratedGamePureStrategy
open Domains.Biology.Ecology.IndirectInvasionsRepeatedPrisonersDilemma
open Domains.Biology.Ecology.AutomatonBestResponse
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

/-- The automaton with one state and no accepting state: it never cooperates. -/
def allDAutomaton : DFA Bool Unit :=
  ⟨fun _ _ => (), (), ∅⟩

/-- The automaton whose state is the co-player's last action, starting in cooperation, that
cooperates in its cooperative state. -/
def tftAutomaton : DFA Bool Bool :=
  ⟨fun _ a => a, true, {true}⟩

/-- Two strategies with the same cooperation probabilities are equal. -/
theorem strategy_eq_of_coop {σ τ : Strategy} (h : ∀ t g, σ.coop t g = τ.coop t g) : σ = τ := by
  obtain ⟨c₁, m₁⟩ := σ
  obtain ⟨c₂, m₂⟩ := τ
  have hc : c₁ = c₂ := funext fun t => funext fun g => h t g
  subst hc
  rfl

/-- The automaton with no accepting state implements always-defect. -/
theorem automatonStrategy_allDAutomaton : (automatonStrategy allDAutomaton).1 = allD := by
  refine strategy_eq_of_coop fun t g => ?_
  have hpure : IsPure allD := isPure_ofAction _
  rw [IsPure.coop_eq_coop_iff (automatonStrategy allDAutomaton).2 hpure]
  have h : (automatonStrategy allDAutomaton).1.coop t g = 1 ↔
      coActions g ∈ allDAutomaton.accepts :=
    ofAction_coop_eq_one_iff
  rw [h]
  simp [DFA.mem_accepts, allDAutomaton, allD_coop_ne_one]

/-- The automaton that remembers the co-player's last action implements tit-for-tat. -/
theorem automatonStrategy_tftAutomaton : (automatonStrategy tftAutomaton).1 = tft := by
  refine strategy_eq_of_coop fun t g => ?_
  rw [IsPure.coop_eq_coop_iff (automatonStrategy tftAutomaton).2 isPure_tft]
  have h : (automatonStrategy tftAutomaton).1.coop t g = 1 ↔ coActions g ∈ tftAutomaton.accepts :=
    ofAction_coop_eq_one_iff
  rw [h]
  cases t with
  | zero => simp [coActions, tft_coop_zero, DFA.mem_accepts, DFA.eval_nil, tftAutomaton]
  | succ t =>
    rw [tft_coop_succ_eq_one_iff, coActions, List.ofFn_succ', List.concat_eq_append,
      DFA.mem_accepts, DFA.eval_append_singleton]
    simp [tftAutomaton, coplayerCoop]

/-- Always-defect never cooperates. -/
theorem cooperates_allDAutomaton (q : Unit) : cooperates allDAutomaton q = false := by
  simp [cooperates, allDAutomaton]

/-- Against always-defect with `T, R, P, S = 5, 3, 1, 0` and `δ = 1 / 2`, the optimal value of
the best-response decision problem is `2`. -/
theorem optimalValue_allDAutomaton (h0 : (0 : ℝ) ≤ 1 / 2) (h1 : (1 / 2 : ℝ) < 1) :
    optimalValue (bestResponseMDP 3 0 5 1 allDAutomaton) (1 / 2)
      (bestResponseMDP_stochastic 3 0 5 1 allDAutomaton) h0 h1 = fun _ => 2 := by
  symm
  refine eq_optimalValue_of_bellman_eq _ h0 h1 (funext fun q => ?_)
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
  · rw [qValue_bestResponseMDP, cooperates_allDAutomaton]
    cases a <;> norm_num [stagePayoff, outcomeIndex, payoffX]
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ false))
    rw [qValue_bestResponseMDP, cooperates_allDAutomaton]
    norm_num [stagePayoff, outcomeIndex, payoffX]

/-- Two copies of always-defect play mutual defection in every round. -/
theorem play_allDAutomaton :
    play (automatonStrategy allDAutomaton).1 (automatonStrategy allDAutomaton).1 = fun _ => 3 := by
  funext t
  rw [play_automatonStrategy, cooperates_allDAutomaton]
  have h : actAt allDAutomaton (automatonStrategy allDAutomaton) t = false := by
    have hc : (automatonStrategy allDAutomaton).1.coop t
        (hist allDAutomaton (automatonStrategy allDAutomaton) t) ≠ 1 := by
      rw [automatonStrategy_allDAutomaton]
      exact allD_coop_ne_one _ _
    simp [actAt, hc]
  rw [h]
  rfl

/-- With `T, R, P, S = 5, 3, 1, 0` and `δ = 1 / 2`, the largest payoff against always-defect is
`1`, and always-defect is a Nash equilibrium. -/
theorem allDAutomaton_isNash :
    IsGreatest (Set.range fun τ : PureStrategy =>
        payoff 3 0 5 1 (1 / 2) τ (automatonStrategy allDAutomaton)) 1 ∧
      (symmetricGame (payoff 3 0 5 1 (1 / 2))).IsNash fun _ => automatonStrategy allDAutomaton := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have H := best_response_value_iteration allDAutomaton 3 0 5 1 h0 h1
  simp only [optimalValue_allDAutomaton h0 h1] at H
  have hval : (1 - 1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [hval] at H
  refine ⟨H.2.2.2.1.1, H.2.2.2.2.2 ?_⟩
  rw [payoff_of_play_const h0 h1 play_allDAutomaton]
  rfl

end DomainsTest.Biology.Ecology.AutomatonBestResponse
