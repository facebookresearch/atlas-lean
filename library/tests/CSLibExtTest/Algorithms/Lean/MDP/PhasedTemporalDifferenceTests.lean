/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.PhasedTemporalDifference
import Mathlib.Tactic

/-!
# Tests for phased temporal differences

* One state with reward `1`, `γ = 1/2`, `V = 2`: one phase with `k = 2` from `W = 0` gives
  `W' = 3/2`, whose error `1/2 = γ^2 · |0 - 2|` is the bias term of the bound (here `c = 0`).
* With `γ = 1/2` and `k = 2`, the noise factor is `(1 - γ^4) / (1 - γ^2) = 5/4` under the root and
  the weight of the error of `W` is `1/4`.
* The value at the last state must be counted in the noise: three states with rewards `0`, `1`
  and `-1`, the last two absorbing and the first moving to each of them with probability `1/2`,
  `γ = 9/10`, `V = (0, 10, -10)`, `k = n = 1` and `W = V`. Every draw of positive probability
  gives the error `9` in the first state, while a bound
  `(1 - γ^k) / (1 - γ) * √(3 log (k / δ) / n) + γ^k ‖W - V‖` with `δ = 1/10` is
  `√(3 log 10) < 9`; the bound of `phasedTD_one_phase` for the same data is
  `18 √(log 60 / 2) ≥ 9`.
-/

open Finset
open Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.PhasedTemporalDifference

-- One state, staying put with probability `1`.
private def stay : Unit → Unit → ℝ := fun _ _ => 1

private theorem stay_rowStochastic : IsRowStochastic stay :=
  ⟨fun _ _ => zero_le_one, fun _ => by simp [stay]⟩

-- The value of the reward `1` with `γ = 1/2` is `2`.
example : chainValue stay stay_rowStochastic (1 / 2) (by norm_num) (by norm_num) (fun _ => 1) =
    fun _ => 2 :=
  (eq_chainValue stay_rowStochastic (by norm_num) (by norm_num) fun _ => by
    simp [stay]; norm_num).symm

-- One phase with `k = 2` and one path from `W = 0` gives `3/2`, at distance `1/2 = γ^2 · 2`
-- from the value `2`.
example (ω : Unit → Fin 1 → ChainPath Unit 2) :
    phaseUpdate (fun _ => (1 : ℝ)) (1 / 2) (fun _ => 0) ω () = 3 / 2 ∧
      |phaseUpdate (fun _ => (1 : ℝ)) (1 / 2) (fun _ => 0) ω () - 2| = (1 / 2) ^ 2 * |0 - 2| := by
  have h : phaseUpdate (fun _ => (1 : ℝ)) (1 / 2) (fun _ => 0) ω () = 3 / 2 := by
    simp only [phaseUpdate, pathReturn, Fin.sum_univ_one]
    norm_num
  refine ⟨h, ?_⟩
  rw [h]
  norm_num

-- With `γ = 1/2` and `k = 2`, the factor under the root is `5/4`.
example : (1 - (1 / 2 : ℝ) ^ (2 * 2)) / (1 - (1 / 2) ^ 2) = 5 / 4 := by norm_num

variable {S : Type*} [Fintype S] [DecidableEq S]

-- With `γ = 1/2` and `k = 2`: one phase is within `c √(5/4) √(log (2|S|/δ) / (2n)) + ‖W - V‖ / 4`.
example {P : S → S → ℝ} (hP : IsRowStochastic P) (r : S → ℝ) {c : ℝ}
    (hc : ∀ s y y', P s y ≠ 0 → P s y' ≠ 0 →
      1 / 2 * (chainValue P hP (1 / 2) (by norm_num) (by norm_num) r y -
        chainValue P hP (1 / 2) (by norm_num) (by norm_num) r y') ≤ c)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Finset (S → Fin n → ChainPath S 2), 1 - δ ≤ ∑ ω ∈ G, phaseMass P ω ∧
      ∀ ω ∈ G, ∀ (W : S → ℝ) (s : S),
        |phaseUpdate r (1 / 2) W ω s - chainValue P hP (1 / 2) (by norm_num) (by norm_num) r s| ≤
          c * Real.sqrt (5 / 4) * Real.sqrt (Real.log (2 * Fintype.card S / δ) / (2 * n)) +
            dist W (chainValue P hP (1 / 2) (by norm_num) (by norm_num) r) / 4 := by
  obtain ⟨G, hG, h⟩ := phasedTD_one_phase hP r (by norm_num) (by norm_num) hc 2 hn hδ
  refine ⟨G, hG, fun ω hω W s => (h ω hω W s).trans (le_of_eq ?_)⟩
  norm_num
  ring

-- Three states: the first moves to each of the two others with probability `1/2`, and the two
-- others are absorbing.
private noncomputable def branch : Fin 3 → Fin 3 → ℝ :=
  fun s y => if s = 0 then (if y = 0 then 0 else 1 / 2) else (if y = s then 1 else 0)

private theorem branch_rowStochastic : IsRowStochastic branch := by
  refine ⟨fun s y => ?_, fun s => ?_⟩
  · simp only [branch]
    split_ifs <;> norm_num
  · fin_cases s <;> simp [branch, Fin.sum_univ_three]
    norm_num

-- With rewards `(0, 1, -1)` and `γ = 9/10`, the value is `(0, 10, -10)`.
private theorem branch_value :
    chainValue branch branch_rowStochastic (9 / 10) (by norm_num) (by norm_num) ![0, 1, -1] =
      ![0, 10, -10] :=
  (eq_chainValue branch_rowStochastic (by norm_num) (by norm_num) fun s => by
    fin_cases s <;> simp [branch, Fin.sum_univ_three] <;> norm_num).symm

-- One phase with `k = n = 1` from the value itself: every draw of positive probability gives the
-- error `9` in the first state, whichever of the two outcomes it has.
private theorem branch_error (ω : Fin 3 → Fin 1 → ChainPath (Fin 3) 1)
    (hω : phaseMass branch ω ≠ 0) :
    |phaseUpdate ![0, 1, -1] (9 / 10)
        (chainValue branch branch_rowStochastic (9 / 10) (by norm_num) (by norm_num) ![0, 1, -1])
        ω 0 -
      chainValue branch branch_rowStochastic (9 / 10) (by norm_num) (by norm_num) ![0, 1, -1] 0| =
      9 := by
  rw [branch_value]
  have h0 : (ω 0 0).1 ≠ 0 := by
    intro h
    apply hω
    have hm : pathMass branch 1 0 (ω 0 0) = 0 := by simp [pathMass, branch, h]
    simp only [phaseMass, Fin.prod_univ_three, Fin.prod_univ_one, hm, zero_mul]
  simp only [phaseUpdate, pathReturn, Fin.sum_univ_one]
  generalize ω 0 0 = p at h0 ⊢
  obtain ⟨y, u⟩ := p
  fin_cases y
  · exact absurd rfl h0
  · norm_num
  · norm_num

-- A bound of the form `(1 - γ^k) / (1 - γ) * √(3 log (k / δ) / n) + γ^k ‖W - V‖`, here with
-- `k = n = 1`, `δ = 1/10` and `W = V`, is below `9`.
private theorem published_form_lt :
    (1 - (9 / 10 : ℝ) ^ 1) / (1 - 9 / 10) * Real.sqrt (3 * Real.log (1 / (1 / 10)) / 1) +
      (9 / 10) ^ 1 * 0 < 9 := by
  have hlog : Real.log 10 ≤ 9 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
    linarith
  have hsq : Real.sqrt (3 * Real.log 10) < 9 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  have e1 : (1 - (9 / 10 : ℝ) ^ 1) / (1 - 9 / 10) = 1 := by norm_num
  have e2 : (1 : ℝ) / (1 / 10) = 10 := by norm_num
  rw [e1, e2, div_one, mul_zero, add_zero, one_mul]
  exact hsq

-- So the draws on which the error in the first state is within that bound have probability `0`.
open scoped Classical in
example : ∑ ω ∈ univ.filter (fun ω : Fin 3 → Fin 1 → ChainPath (Fin 3) 1 =>
      |phaseUpdate ![0, 1, -1] (9 / 10)
          (chainValue branch branch_rowStochastic (9 / 10) (by norm_num) (by norm_num) ![0, 1, -1])
          ω 0 -
        chainValue branch branch_rowStochastic (9 / 10) (by norm_num) (by norm_num) ![0, 1, -1] 0|
        ≤ (1 - (9 / 10 : ℝ) ^ 1) / (1 - 9 / 10) * Real.sqrt (3 * Real.log (1 / (1 / 10)) / 1) +
          (9 / 10) ^ 1 * 0), phaseMass branch ω = 0 :=
  sum_eq_zero fun ω hω => by
    by_contra h
    have h1 := (mem_filter.1 hω).2
    rw [branch_error ω h] at h1
    linarith [published_form_lt]

-- The bound of `phasedTD_one_phase` for the same data: `c = 18`, the noise factor is `1`, and the
-- bound `18 √(log 60 / 2)` is at least `9`.
example : 9 ≤ 18 * Real.sqrt ((1 - (9 / 10 : ℝ) ^ (2 * 1)) / (1 - (9 / 10) ^ 2)) *
      Real.sqrt (Real.log (2 * Fintype.card (Fin 3) / (1 / 10)) / (2 * (1 : ℕ))) +
      (9 / 10) ^ 1 *
        dist (chainValue branch branch_rowStochastic (9 / 10) (by norm_num) (by norm_num)
          ![0, 1, -1]) (chainValue branch branch_rowStochastic (9 / 10) (by norm_num)
            (by norm_num) ![0, 1, -1]) ∧
    ∃ G : Finset (Fin 3 → Fin 1 → ChainPath (Fin 3) 1), 1 - 1 / 10 ≤ ∑ ω ∈ G, phaseMass branch ω ∧
      ∀ ω ∈ G, ∀ (W : Fin 3 → ℝ) (s : Fin 3),
        |phaseUpdate ![0, 1, -1] (9 / 10) W ω s -
          chainValue branch branch_rowStochastic (9 / 10) (by norm_num) (by norm_num)
            ![0, 1, -1] s| ≤
          18 * Real.sqrt ((1 - (9 / 10 : ℝ) ^ (2 * 1)) / (1 - (9 / 10) ^ 2)) *
            Real.sqrt (Real.log (2 * Fintype.card (Fin 3) / (1 / 10)) / (2 * (1 : ℕ))) +
          (9 / 10) ^ 1 * dist W (chainValue branch branch_rowStochastic (9 / 10) (by norm_num)
            (by norm_num) ![0, 1, -1]) := by
  refine ⟨?_, phasedTD_one_phase (γ := 9 / 10) (c := 18) (δ := 1 / 10) branch_rowStochastic
    ![0, 1, -1] (by norm_num) (by norm_num) (fun s y y' _ _ => ?_) 1 one_pos (by norm_num)⟩
  · have hlog : 1 / 2 ≤ Real.log 60 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 60 by norm_num)
      rw [one_div, Real.log_inv] at this
      linarith
    have h1 : Real.sqrt ((1 - (9 / 10 : ℝ) ^ (2 * 1)) / (1 - (9 / 10) ^ 2)) = 1 := by norm_num
    have h2 : (1 / 2 : ℝ) ≤
        Real.sqrt (Real.log (2 * Fintype.card (Fin 3) / (1 / 10)) / (2 * (1 : ℕ))) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num [Fintype.card_fin]; linarith)]
      norm_num [Fintype.card_fin]
      linarith
    rw [h1, dist_self]
    linarith
  · rw [branch_value]
    fin_cases y <;> fin_cases y' <;> norm_num

end CSLibExtTest.Algorithms.Lean.MDP.PhasedTemporalDifference
