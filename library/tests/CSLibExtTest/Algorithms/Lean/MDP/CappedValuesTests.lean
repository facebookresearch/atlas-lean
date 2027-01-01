/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.CappedValues
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Capped values: tests

* A cap above the largest value changes nothing.
* One state with a constant reward: the capped value is the smaller of the optimal value and the
  cap, for positive and negative rewards.
* The example of the sharp bound: both greedy choices, with losses `0` and `9/2`.
* A reward of `1/10` for the worse road makes it the only greedy choice, with the loss `22/5`,
  below `γ m = 9/2`.
* A state worth less than the cap is underestimated: with the reward `-5` in the first state, it
  is worth `4` and its capped value is `-1/2`.
* With `γ = 0` a greedy policy of the capped value is optimal.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.CappedValuesTests

open Cslib.Algorithms.Lean.MarkovDecision

/-! ### A cap above the largest value -/

-- With the cap `10 = max V*` the capped value is the optimal value `(9, 10, 5)`.
example : ∃ (hM : cappedExample.Stochastic) (hγ0 : (0 : ℝ) ≤ 9 / 10) (hγ1 : (9 / 10 : ℝ) < 1),
    cappedValue cappedExample (9 / 10) 10 hM hγ0 hγ1 = ![9, 10, 5] := by
  obtain ⟨hM, hγ0, hγ1, hopt, -⟩ := cappedExample_spec
  refine ⟨hM, hγ0, hγ1, ?_⟩
  rw [((cappedValue_gap hM hγ0 hγ1 10).2.2.2 ?_), hopt]
  rw [hopt]
  refine Finset.sup'_le _ _ fun s _ => ?_
  fin_cases s <;> norm_num

/-! ### One state -/

-- One state and one action with the reward `r`.
@[nolint docBlame]
def oneState (r : ℝ) : MDP Unit Unit ℝ where
  reward _ _ := r
  prob _ _ _ := 1

-- The one-state process is stochastic.
theorem oneState_stochastic (r : ℝ) : (oneState r).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

-- The capped value of the one-state process with `γ = 1/2` is `min (2 r) c`.
theorem cappedValue_oneState (r c : ℝ) :
    cappedValue (oneState r) (1 / 2) c (oneState_stochastic r) (by norm_num) (by norm_num) () =
      min (2 * r) c := by
  have h := ((cappedValue_spec (oneState_stochastic r) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) c).2.2.1 (fun _ => min (2 * r) c) ?_)
  · exact (congrFun h ()).symm
  · funext u
    simp only [cappedBellman, bellman, qValue, oneState, Finset.univ_unique, Finset.sup'_singleton,
      Finset.sum_singleton, one_mul]
    rcases le_total (2 * r) c with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
      ring
    · rw [min_eq_right h]
      rcases le_total (r + 1 / 2 * c) c with h' | h'
      · rw [min_eq_left h']
        linarith
      · rw [min_eq_right h']

-- With the reward `1` the optimal value is `2`: the cap `1` gives `1`, the cap `3` gives `2`.
example : cappedValue (oneState 1) (1 / 2) 1 (oneState_stochastic 1) (by norm_num) (by norm_num)
      () = 1 ∧
    cappedValue (oneState 1) (1 / 2) 3 (oneState_stochastic 1) (by norm_num) (by norm_num)
      () = 2 := by
  rw [cappedValue_oneState, cappedValue_oneState]
  norm_num

-- With the reward `-1` the optimal value is `-2`: the cap `-3` gives `-3`.
example : cappedValue (oneState (-1)) (1 / 2) (-3) (oneState_stochastic (-1)) (by norm_num)
      (by norm_num) () = -3 := by
  rw [cappedValue_oneState]
  norm_num

/-! ### Two roads -/

-- The process of the example with the rewards `r₀` and `r₁` for the two actions in state `0`.
@[nolint docBlame]
noncomputable def twoRoads (r₀ r₁ : ℝ) : MDP (Fin 3) (Fin 2) ℝ where
  reward s a := if s = 1 then 1 else if s = 2 then 1 / 2 else if a = 0 then r₀ else r₁
  prob := cappedExample.prob

-- The two-roads process is stochastic.
theorem twoRoads_stochastic (r₀ r₁ : ℝ) : (twoRoads r₀ r₁).Stochastic := by
  obtain ⟨hM, -⟩ := cappedExample_spec
  exact hM

-- Its action values.
theorem qValue_twoRoads (r₀ r₁ : ℝ) (V : Fin 3 → ℝ) (s : Fin 3) (a : Fin 2) :
    qValue (twoRoads r₀ r₁) (9 / 10) V s a =
      (if s = 1 then 1 else if s = 2 then 1 / 2 else if a = 0 then r₀ else r₁) + 9 / 10 *
        (if s = 0 then (if a = 0 then V 1 else V 2) else V s) := by
  simp only [qValue, twoRoads, cappedExample, Fin.sum_univ_three]
  fin_cases s <;> fin_cases a <;> simp

-- Its Bellman operator, with two actions.
theorem bellman_twoRoads (r₀ r₁ : ℝ) (V : Fin 3 → ℝ) (s : Fin 3) :
    bellman (twoRoads r₀ r₁) (9 / 10) V s =
      max (qValue (twoRoads r₀ r₁) (9 / 10) V s 0) (qValue (twoRoads r₀ r₁) (9 / 10) V s 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun b _ => ?_)
    (max_le (Finset.le_sup' _ (Finset.mem_univ 0)) (Finset.le_sup' _ (Finset.mem_univ 1)))
  fin_cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

/-! ### The example: both greedy choices -/

-- The good road is also greedy for the capped value, and it is optimal.
example : ∃ (hM : cappedExample.Stochastic) (hγ0 : (0 : ℝ) ≤ 9 / 10) (hγ1 : (9 / 10 : ℝ) < 1),
    policyValue cappedExample (9 / 10) hM hγ0 hγ1 ![0, 0, 0] = ![9, 10, 5] ∧
      optimalValue cappedExample (9 / 10) hM hγ0 hγ1 0 -
        policyValue cappedExample (9 / 10) hM hγ0 hγ1 ![0, 0, 0] 0 = 0 := by
  obtain ⟨hM, hγ0, hγ1, hopt, -, -, -, -⟩ := cappedExample_spec
  have hpol : policyValue cappedExample (9 / 10) hM hγ0 hγ1 ![0, 0, 0] = ![9, 10, 5] := by
    refine (eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 _ ?_).symm
    funext s
    have h := qValue_twoRoads 0 0 ![9, 10, 5] s (![0, 0, 0] s)
    simp only [twoRoads] at h
    simp only [policyBellman]
    have e : cappedExample = twoRoads 0 0 := by
      simp only [cappedExample, twoRoads, MDP.mk.injEq, and_true]
      funext s a
      split_ifs <;> rfl
    rw [e, qValue_twoRoads]
    fin_cases s <;> norm_num
  refine ⟨hM, hγ0, hγ1, hpol, ?_⟩
  rw [hopt, hpol]
  norm_num

-- The bad road is greedy too and loses `9/2`, the bound `γ m` with every hypothesis.
example : ∃ (hM : cappedExample.Stochastic) (hγ0 : (0 : ℝ) ≤ 9 / 10) (hγ1 : (9 / 10 : ℝ) < 1),
    ∀ s, optimalValue cappedExample (9 / 10) hM hγ0 hγ1 s -
      policyValue cappedExample (9 / 10) hM hγ0 hγ1 ![1, 0, 0] s ≤
        9 / 10 * max (Finset.univ.sup' Finset.univ_nonempty
          (optimalValue cappedExample (9 / 10) hM hγ0 hγ1) - 5) 0 := by
  obtain ⟨hM, hγ0, hγ1, -, -, hgreedy, -⟩ := cappedExample_spec
  exact ⟨hM, hγ0, hγ1, (policyValue_greedy_cappedValue hM hγ0 hγ1 5 _ (hgreedy _)).2⟩

/-! ### A small reward for the bad road -/

-- With the reward `1/10` for the bad road, the capped value is `(23/5, 5, 5)`, the bad road is the
-- only greedy choice in state `0`, its value there is `23/5`, and it loses `22/5 ≤ 9/2`.
example : let N := twoRoads 0 (1 / 10)
    ∃ (hM : N.Stochastic) (hγ0 : (0 : ℝ) ≤ 9 / 10) (hγ1 : (9 / 10 : ℝ) < 1),
      cappedValue N (9 / 10) 5 hM hγ0 hγ1 = ![23 / 5, 5, 5] ∧
      qValue N (9 / 10) (cappedValue N (9 / 10) 5 hM hγ0 hγ1) 0 0 <
        qValue N (9 / 10) (cappedValue N (9 / 10) 5 hM hγ0 hγ1) 0 1 ∧
      policyValue N (9 / 10) hM hγ0 hγ1 ![1, 0, 0] 0 = 23 / 5 ∧
      optimalValue N (9 / 10) hM hγ0 hγ1 0 - policyValue N (9 / 10) hM hγ0 hγ1 ![1, 0, 0] 0 =
        22 / 5 ∧ (22 / 5 : ℝ) ≤ 9 / 10 * (10 - 5) := by
  intro N
  have hM := twoRoads_stochastic 0 (1 / 10)
  have hγ0 : (0 : ℝ) ≤ 9 / 10 := by norm_num
  have hγ1 : (9 / 10 : ℝ) < 1 := by norm_num
  have hcap : cappedValue N (9 / 10) 5 hM hγ0 hγ1 = ![23 / 5, 5, 5] := by
    refine ((cappedValue_spec hM hγ0 hγ1 5).2.2.1 _ ?_).symm
    funext s
    simp only [cappedBellman]
    rw [bellman_twoRoads, qValue_twoRoads, qValue_twoRoads]
    fin_cases s <;> norm_num
  have hopt : optimalValue N (9 / 10) hM hγ0 hγ1 = ![9, 10, 5] := by
    refine (eq_optimalValue_of_bellman_eq hM hγ0 hγ1 ?_).symm
    funext s
    rw [bellman_twoRoads, qValue_twoRoads, qValue_twoRoads]
    fin_cases s <;> norm_num
  have hpol : policyValue N (9 / 10) hM hγ0 hγ1 ![1, 0, 0] = ![23 / 5, 10, 5] := by
    refine (eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 _ ?_).symm
    funext s
    simp only [policyBellman]
    rw [qValue_twoRoads]
    fin_cases s <;> norm_num
  refine ⟨hM, hγ0, hγ1, hcap, ?_, by rw [hpol]; rfl, ?_, by norm_num⟩
  · rw [hcap, qValue_twoRoads, qValue_twoRoads]
    norm_num
  · rw [hopt, hpol]
    norm_num

/-! ### A state worth less than the cap -/

-- With the reward `-5` in state `0`, that state is worth `4 < 5` and its capped value is `-1/2`:
-- it is underestimated by `9/2`.
example : let N := twoRoads (-5) (-5)
    ∃ (hM : N.Stochastic) (hγ0 : (0 : ℝ) ≤ 9 / 10) (hγ1 : (9 / 10 : ℝ) < 1),
      optimalValue N (9 / 10) hM hγ0 hγ1 0 = 4 ∧ cappedValue N (9 / 10) 5 hM hγ0 hγ1 0 = -1 / 2 ∧
        optimalValue N (9 / 10) hM hγ0 hγ1 0 - cappedValue N (9 / 10) 5 hM hγ0 hγ1 0 = 9 / 2 := by
  intro N
  have hM := twoRoads_stochastic (-5) (-5)
  have hγ0 : (0 : ℝ) ≤ 9 / 10 := by norm_num
  have hγ1 : (9 / 10 : ℝ) < 1 := by norm_num
  have hcap : cappedValue N (9 / 10) 5 hM hγ0 hγ1 = ![-1 / 2, 5, 5] := by
    refine ((cappedValue_spec hM hγ0 hγ1 5).2.2.1 _ ?_).symm
    funext s
    simp only [cappedBellman]
    rw [bellman_twoRoads, qValue_twoRoads, qValue_twoRoads]
    fin_cases s <;> norm_num
  have hopt : optimalValue N (9 / 10) hM hγ0 hγ1 = ![4, 10, 5] := by
    refine (eq_optimalValue_of_bellman_eq hM hγ0 hγ1 ?_).symm
    funext s
    rw [bellman_twoRoads, qValue_twoRoads, qValue_twoRoads]
    fin_cases s <;> norm_num
  refine ⟨hM, hγ0, hγ1, by rw [hopt]; rfl, by rw [hcap]; rfl, ?_⟩
  rw [hopt, hcap]
  norm_num

/-! ### No discount -/

-- With `γ = 0` a greedy policy of the capped value loses nothing.
example : ∃ (hM : cappedExample.Stochastic) (hγ0 : (0 : ℝ) ≤ 0) (hγ1 : (0 : ℝ) < 1),
    ∀ s, optimalValue cappedExample 0 hM hγ0 hγ1 s -
      policyValue cappedExample 0 hM hγ0 hγ1
        (greedy cappedExample 0 (cappedValue cappedExample 0 5 hM hγ0 hγ1)) s ≤ 0 := by
  obtain ⟨hM, -⟩ := cappedExample_spec
  refine ⟨hM, le_rfl, zero_lt_one, fun s => ?_⟩
  have h := (policyValue_greedy_cappedValue hM le_rfl zero_lt_one 5 _
    (policyBellman_greedy _)).2 s
  rwa [zero_mul] at h

end CSLibExtTest.Algorithms.Lean.MDP.CappedValuesTests
