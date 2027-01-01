/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.RobustL1Ball
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for robustness to errors of the transition laws in the $\ell^1$ distance

* For the fair law on two states and the values $0$ and $1$, the worst mean within distance $1/2$
  is $1/4$.
* At distance $0$ the worst mean is the mean, for every law on a finite nonempty set.
* A process with two states, one action, rewards $1$ and $0$ and transition probabilities $1/2$
  satisfies the condition of the robust theorems for $\beta = 1$: with discount $1/2$ its optimal
  value is $(3/2, 1/2)$ and its robust value is $(1, 0)$, the optimal value minus $1/2$.
* In the process of the gamble the condition fails: a transition probability is $0 < 1/5$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.RobustL1Ball

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.RobustL1Ball
  Finset

-- the fair law on two states and the values `0` and `1`
example : worstNext (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 1] (1 / 2) = 1 / 4 := by
  have hinf : univ.inf' univ_nonempty (![0, 1] : Fin 2 → ℝ) = 0 :=
    le_antisymm (Finset.inf'_le (![0, 1] : Fin 2 → ℝ) (mem_univ 0))
      (Finset.le_inf' _ _ fun s _ => by fin_cases s <;> norm_num)
  rw [(worstNext_bounds (fun s => by fin_cases s <;> norm_num) (by norm_num [Fin.sum_univ_two])
    (by norm_num) _).2 1 (by norm_num) (fun s _ => by fin_cases s <;> norm_num), hinf,
    Fin.sum_univ_two]
  norm_num

-- at distance `0` the worst mean is the mean
example {S : Type*} [Fintype S] [Nonempty S] (p V : S → ℝ) (hp0 : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) : worstNext p V 0 = ∑ s, p s * V s := by
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image univ V univ_nonempty
  rw [(worstNext_bounds hp0 hp1 le_rfl V).2 s₀ (by simpa using hp0 s₀)
    (fun s _ => hs₀ s (mem_univ s))]
  ring

/-- Two states, one action, rewards `1` and `0`, every transition probability `1 / 2`. -/
private noncomputable def coinMDP : MDP (Fin 2) (Fin 1) ℝ where
  reward s _ := ![1, 0] s
  prob _ _ _ := 1 / 2

private lemma coinMDP_stochastic : coinMDP.Stochastic :=
  ⟨fun _ _ _ => by norm_num [coinMDP], fun _ _ => by norm_num [coinMDP, Fin.sum_univ_two]⟩

private lemma coinMDP_bellman : bellman coinMDP (1 / 2) ![3 / 2, 1 / 2] = ![3 / 2, 1 / 2] := by
  funext s
  have h : ∀ f : Fin 1 → ℝ, univ.sup' univ_nonempty f = f 0 := fun f =>
    le_antisymm (Finset.sup'_le _ _ fun a _ => by fin_cases a; rfl) (Finset.le_sup' f (mem_univ 0))
  simp only [bellman, h]
  fin_cases s <;> norm_num [qValue, coinMDP, Fin.sum_univ_two]

-- the robust value of the coin process is its optimal value minus `1 / 2`
example (W : Fin 2 → ℝ) :
    (∀ s, W s = univ.sup' univ_nonempty
      (fun a => coinMDP.reward s a + 1 / 2 * worstNext (coinMDP.prob s a) W 1)) ↔
      W = ![1, 0] := by
  have hsup : univ.sup' univ_nonempty (![3 / 2, 1 / 2] : Fin 2 → ℝ) = 3 / 2 :=
    le_antisymm (Finset.sup'_le _ _ fun s _ => by fin_cases s <;> norm_num)
      (Finset.le_sup' (![3 / 2, 1 / 2] : Fin 2 → ℝ) (mem_univ 0))
  have hinf : univ.inf' univ_nonempty (![3 / 2, 1 / 2] : Fin 2 → ℝ) = 1 / 2 :=
    le_antisymm (Finset.inf'_le (![3 / 2, 1 / 2] : Fin 2 → ℝ) (mem_univ 1))
      (Finset.le_inf' _ _ fun s _ => by fin_cases s <;> norm_num)
  rw [(robust_value_eq coinMDP_stochastic (by norm_num) (fun _ _ _ => by norm_num [coinMDP])
    (by norm_num) (by norm_num) coinMDP_bellman).1 W, hsup, hinf]
  constructor <;> intro h <;> rw [h] <;> funext s <;> fin_cases s <;> norm_num

-- the condition of the robust theorems fails in the process of the gamble
example : gambleMDP.prob 0 0 0 < (2 / 5 : ℝ) / 2 := by
  norm_num [gambleMDP]

end CSLibExtTest.Algorithms.Lean.MDP.RobustL1Ball
