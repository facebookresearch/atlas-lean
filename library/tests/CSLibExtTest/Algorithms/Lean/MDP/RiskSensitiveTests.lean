/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.RiskSensitive

/-!
# Tests for risk-sensitive Markov decision processes

A sure reward against a fair bet, over two steps. State `0` is the start: the action `false`
pays `1/2` and moves to the absorbing state `2`; the action `true` pays `0` and moves to state
`1` or to state `2` with probability `1/2` each. State `1` pays `1` and state `2` pays `0`, and
both move to state `2`. The total reward is `1/2` for the sure action and `0` or `1` with
probability `1/2` each for the bet, so the risk-neutral values agree.

* With `β = log 2` (risk seeking), the bet has value `log (3/2) / log 2 > 1/2` and is chosen.
* With `β = -log 2` (risk averse), the bet has value `log (4/3) / log 2 < 1/2` and the sure reward
  is chosen.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.RiskSensitive

namespace CSLibExtTest.Algorithms.Lean.MDP.RiskSensitive

/-- The sure reward against the fair bet. -/
noncomputable def betM : MDP (Fin 3) Bool ℝ :=
  ⟨fun s a => if s = 0 then (if a then 0 else 1 / 2) else if s = 1 then 1 else 0,
    fun s a y => if s = 0 ∧ a = true then (if y = 0 then 0 else 1 / 2)
      else (if y = 2 then 1 else 0)⟩

theorem betM_stochastic : betM.Stochastic :=
  ⟨fun s a y => by simp only [betM]; split_ifs <;> norm_num,
    fun s a => by
      simp only [betM, Fin.sum_univ_three]
      split_ifs <;> simp_all
      norm_num⟩

/-- The values of the risk-sensitive recursion. -/
noncomputable def Vrec (β : ℝ) : ℕ → Fin 3 → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun s => univ.sup' univ_nonempty fun a =>
      betM.reward s a + Real.log (∑ y, betM.prob s a y * Real.exp (β * Vrec β k y)) / β

theorem sup'_bool (f : Bool → ℝ) : univ.sup' univ_nonempty f = max (f true) (f false) :=
  le_antisymm (sup'_le _ _ fun b _ => by cases b <;> simp)
    (max_le (le_sup' f (mem_univ _)) (le_sup' f (mem_univ _)))

/-- After one step the value is the best immediate reward. -/
theorem Vrec_one (β : ℝ) : Vrec β 1 = ![1 / 2, 1, 0] := by
  funext s
  fin_cases s <;> norm_num [Vrec, sup'_bool, betM, Fin.sum_univ_three]

/-- The bracket of the bet at the start, for `β ≠ 0`. -/
theorem bet_bracket (β : ℝ) :
    betM.reward 0 true + Real.log (∑ y, betM.prob 0 true y * Real.exp (β * Vrec β 1 y)) / β =
      Real.log ((Real.exp β + 1) / 2) / β := by
  rw [Vrec_one]
  norm_num [betM, Fin.sum_univ_three]
  ring_nf

/-- The bracket of the sure reward at the start. -/
theorem sure_bracket (β : ℝ) :
    betM.reward 0 false + Real.log (∑ y, betM.prob 0 false y * Real.exp (β * Vrec β 1 y)) / β =
      1 / 2 := by
  rw [Vrec_one]
  norm_num [betM, Fin.sum_univ_three]

theorem Vrec_two_start (β : ℝ) :
    Vrec β 2 0 = max (Real.log ((Real.exp β + 1) / 2) / β) (1 / 2) := by
  rw [← bet_bracket, ← sure_bracket]
  exact sup'_bool _

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- Risk seeking: the bet is worth `log (3/2) / log 2`, more than the sure `1/2`. -/
example : Vrec (Real.log 2) 2 0 = Real.log (3 / 2) / Real.log 2 ∧
    1 / 2 < Real.log (3 / 2) / Real.log 2 := by
  have hlt : 1 / 2 < Real.log (3 / 2) / Real.log 2 := by
    rw [lt_div_iff₀ log_two_pos]
    have : Real.log 2 < Real.log ((3 / 2) ^ 2) :=
      Real.log_lt_log two_pos (by norm_num)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  refine ⟨?_, hlt⟩
  rw [Vrec_two_start, Real.exp_log two_pos]
  norm_num
  exact hlt.le

/-- Risk aversion: the bet is worth `log (4/3) / log 2`, less than the sure `1/2`. -/
example : Vrec (-Real.log 2) 2 0 = 1 / 2 ∧
    Real.log ((Real.exp (-Real.log 2) + 1) / 2) / -Real.log 2 = Real.log (4 / 3) / Real.log 2 ∧
    Real.log (4 / 3) / Real.log 2 < 1 / 2 := by
  have he : Real.log ((Real.exp (-Real.log 2) + 1) / 2) / -Real.log 2 =
      Real.log (4 / 3) / Real.log 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos, div_neg, ← neg_div]
    congr 1
    rw [← Real.log_inv]
    norm_num
  have hlt : Real.log (4 / 3) / Real.log 2 < 1 / 2 := by
    rw [div_lt_iff₀ log_two_pos]
    have : Real.log ((4 / 3) ^ 2) < Real.log 2 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  refine ⟨?_, he, hlt⟩
  rw [Vrec_two_start, he]
  exact max_eq_right hlt.le

/-- The risk-neutral value at the start is `1/2`, and the gap of `riskSensitive_robust_gap` is
at most `log 2 / 2` for `β = log 2`. -/
example : FiniteHorizon.finiteHorizonValue betM 1 2 0 = 1 / 2 ∧
    |Vrec (Real.log 2) 2 0 - FiniteHorizon.finiteHorizonValue betM 1 2 0| ≤
      |Real.log 2| * ((2 : ℕ) * (1 : ℝ)) ^ 2 / 8 := by
  refine ⟨?_, ?_⟩
  · simp only [FiniteHorizon.finiteHorizonValue, valueIteration, Function.iterate_succ_apply',
      Function.iterate_zero_apply, bellman, qValue, sup'_bool, betM, Fin.sum_univ_three]
    norm_num
  · have hr : ∀ s a, betM.reward s a ∈ Set.Icc (0 : ℝ) (0 + 1) := fun s a => by
      simp only [betM]; split_ifs <;> norm_num
    exact ((riskSensitive_robust_gap betM_stochastic log_two_pos.ne').2 0 1 hr).2
      (Vrec (Real.log 2)) 2 (fun _ => rfl) (fun _ _ => rfl) 0

end CSLibExtTest.Algorithms.Lean.MDP.RiskSensitive
