/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.BestResultOfEpisode
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# When only the best result of an episode counts: tests

* An episode of no step: the value is the result in hand.
* One action: the only rule attains the dynamic program.
* A result in hand above every reward: nothing more can be gained.
* Negative rewards: the risky choice shifted down by `1`.
* The risky choice with all its numbers, and the bound by the sum on it.
* The trap with `n = 2` and `ε = 1/2`.
* The hidden choice: the rule that always takes the sure action at the end loses.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.BestResultOfEpisodeTests

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.HistoryPolicy
  Cslib.Algorithms.Lean.MarkovDecision.BestResult

-- The largest of two numbers indexed by `Fin 2`.
private theorem sup'_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (Finset.sup'_le _ _ fun b _ => by fin_cases b <;> simp)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))

/-! ### An episode of no step -/

-- With no step the dynamic program is the result in hand, and every policy earns it.
example {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [Nonempty A] (M : MDP S A ℝ)
    (hM : M.Stochastic) (r : S → A → S → ℝ) (s₀ : S) (m : ℝ)
    (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) :
    bestValue M r 0 s₀ m = m ∧ expectedBest M hM r π s₀ 0 m ≤ m :=
  ⟨rfl, (expectedBest_le_bestValue M hM r s₀ 0 m).1 π⟩

/-! ### One action -/

-- With one action, the rule that always takes it attains the dynamic program.
example {S : Type} [Fintype S] [DecidableEq S] (M : MDP S Unit ℝ) (hM : M.Stochastic)
    (r : S → Unit → S → ℝ) (s₀ : S) (n : ℕ) (m : ℝ) :
    expectedBest M hM r (ofRule r (fun _ _ _ => ()) n m) s₀ n m = bestValue M r n s₀ m :=
  (expectedBest_le_bestValue M hM r (available := fun _ => Set.univ) s₀ n m).2.1 _
    fun _ _ _ _ => le_rfl

/-! ### A result in hand above every reward -/

-- When the result in hand is at least every reward, nothing more can be gained.
example {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A ℝ)
    (hM : M.Stochastic) (r : S → A → S → ℝ) {m : ℝ} (hm : ∀ s a s', r s a s' ≤ m) :
    ∀ n s, bestValue M r n s m = m := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    have h : ∀ a, ∑ s', M.prob s a s' * bestValue M r n s' (max m (r s a s')) = m := fun a => by
      simp only [max_eq_left (hm s a _), ih, ← Finset.sum_mul, hM.2 s a, one_mul]
    simp only [bestValue, h, Finset.sup'_const]

/-! ### Negative rewards -/

-- The risky choice with every reward lowered by `1`, and `-1` in hand: the value is lowered
-- by `1`, and the properties of the dynamic program still hold.
example : bestValue riskProblem (fun s a s' => riskReward s a s' - 1) 2 0 (-1) = -3 / 8 ∧
    -1 ≤ bestValue riskProblem (fun s a s' => riskReward s a s' - 1) 2 0 (-1) := by
  refine ⟨?_, (bestValue_mono riskProblem riskProblem_stochastic _).2.1 2 0 (-1)⟩
  simp [bestValue, sup'_two, riskProblem, riskReward, Fin.sum_univ_two]
  norm_num

/-! ### The risky choice -/

-- The values of the two last actions with nothing and with `1/2` in hand.
example : bestQ riskProblem riskReward 0 0 0 0 = 1 / 2 ∧
    bestQ riskProblem riskReward 0 0 0 1 = 1 / 4 ∧
    bestQ riskProblem riskReward 0 0 (1 / 2) 0 = 1 / 2 ∧
    bestQ riskProblem riskReward 0 0 (1 / 2) 1 = 5 / 8 :=
  ⟨(bestValue_riskProblem.1 0).1, (bestValue_riskProblem.1 0).2, (bestValue_riskProblem.2.1 0).1,
    (bestValue_riskProblem.2.1 0).2⟩

-- The largest value over two steps and the values of the four plans.
example : bestValue riskProblem riskReward 2 0 0 = 5 / 8 ∧
    expectedBest riskProblem riskProblem_stochastic riskReward (firstThen 0 1) 0 2 0 = 5 / 8 ∧
    expectedBest riskProblem riskProblem_stochastic riskReward (firstThen 1 0) 0 2 0 = 5 / 8 ∧
    expectedBest riskProblem riskProblem_stochastic riskReward (firstThen 0 0) 0 2 0 = 1 / 2 ∧
    expectedBest riskProblem riskProblem_stochastic riskReward (firstThen 1 1) 0 2 0 =
      7 / 16 := by
  obtain ⟨-, -, h, h1, h2, h3, h4⟩ := bestValue_riskProblem
  exact ⟨h 0, h1, h2, h3, h4⟩

-- The plan that plays the risky action twice earns less than the best value.
example : expectedBest riskProblem riskProblem_stochastic riskReward (firstThen 1 1) 0 2 0 <
    bestValue riskProblem riskReward 2 0 0 := by
  rw [bestValue_riskProblem.2.2.2.2.2.2, bestValue_riskProblem.2.2.1 0]
  norm_num

-- The rewards of the risky choice are nonnegative, so the expected sum of a plan lies between
-- its expected best result and twice it.
example : expectedBest riskProblem riskProblem_stochastic riskReward (firstThen 0 1) 0 2 0 ≤
      expectedSum riskProblem riskProblem_stochastic riskReward (firstThen 0 1) 0 2 ∧
    expectedSum riskProblem riskProblem_stochastic riskReward (firstThen 0 1) 0 2 ≤
      2 * expectedBest riskProblem riskProblem_stochastic riskReward (firstThen 0 1) 0 2 0 := by
  have hr : ∀ s a s', 0 ≤ riskReward s a s' := fun s a s' => by
    simp only [riskReward]
    split_ifs <;> norm_num
  exact_mod_cast (expectedBest_le_expectedSum riskProblem riskProblem_stochastic riskReward hr 0
    2).1 (firstThen 0 1)

/-! ### The trap -/

-- With `n = 2` and `ε = 1/2`, the largest expected best result is `3/2` and every policy of
-- largest expected sum has the expected best result `1`.
example : bestValue trapProblem (trapReward ((2 : ℕ) - 1 / 2)) 2 0 0 = 3 / 2 ∧
    ∀ π : HistoryPolicy (fun _ : Fin 3 => (Set.univ : Set (Fin 2))),
      (∀ π' : HistoryPolicy (fun _ : Fin 3 => (Set.univ : Set (Fin 2))),
        expectedSum trapProblem trapProblem_stochastic (trapReward ((2 : ℕ) - 1 / 2)) π' 0 2 ≤
          expectedSum trapProblem trapProblem_stochastic (trapReward ((2 : ℕ) - 1 / 2)) π 0 2) →
      expectedBest trapProblem trapProblem_stochastic (trapReward ((2 : ℕ) - 1 / 2)) π 0 2 0 =
        1 := by
  obtain ⟨-, h2, h3⟩ := expectedBest_trapProblem (n := 2) le_rfl (ε := 1 / 2) (by norm_num)
    (by norm_num)
  refine ⟨?_, h2⟩
  rw [h3]
  norm_num

/-! ### The hidden choice -/

-- The policy that always takes the action `0` earns less than the largest expected best result.
example : expectedBest hiddenProblem hiddenProblem_stochastic hiddenReward
      (ofStationary fun _ => 0) 0 3 0 < bestValue hiddenProblem hiddenReward 3 0 0 := by
  rw [bestValue_hiddenProblem.2]
  exact (bestValue_hiddenProblem.1 (fun _ _ => PMF.pure 0) _ fun _ _ => rfl).trans_lt
    (by norm_num)

end CSLibExtTest.Algorithms.Lean.MDP.BestResultOfEpisodeTests
