/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.MarkovChain.Cutoff

/-! Test the worst starting row, equality at the mixing threshold, and constant families. -/

open Filter Matrix Topology MathlibExt.Probability.MarkovMixing

private noncomputable def twoState : MixingChain (Fin 2) where
  P := !![5 / 6, 1 / 6; 1 / 2, 1 / 2]
  π := ![3 / 4, 1 / 4]
  stochastic := by
    rw [mem_rowStochastic_iff_sum]
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num
    · intro i; fin_cases i <;> norm_num [Fin.sum_univ_two]
  primitive := by
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num
    · refine ⟨1, Nat.one_pos, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> norm_num
  law := by
    constructor
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  stationary := by
    funext j
    fin_cases j <;> norm_num [vecMul, dotProduct, Fin.sum_univ_two]

-- At time zero the less likely state realizes the maximum, not the first row.
private theorem distance_zero : twoState.distance 0 = 3 / 4 := by
  norm_num [MixingChain.distance, twoState, tvRow, Finset.univ_fin2, Finset.sup'_insert,
    Matrix.one_apply, max_def]

private theorem distance_one : twoState.distance 1 = 1 / 4 := by
  norm_num [MixingChain.distance, twoState, tvRow, Finset.univ_fin2, Finset.sup'_insert,
    max_def]

-- The first time at the threshold counts, even without a strict inequality.
private theorem first_quarter : twoState.mixingTime (1 / 4) = 1 := by
  have h := twoState.mixingTime_isLeast (show (0 : ℝ) < 1 / 4 by norm_num)
  refine h.unique ⟨distance_one.le, fun t ht => ?_⟩
  change twoState.distance t ≤ 1 / 4 at ht
  by_contra! hlt
  have : t = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)
  norm_num [this, distance_zero] at ht

-- Even the early side of a proposed window stays uniformly below one.
private theorem not_window (t w : ℕ → ℝ) : ¬ HasCutoffWindow (fun _ => twoState) t w := by
  intro h
  obtain ⟨c, hc⟩ := (h.2.2.eventually (lt_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num))).exists
  obtain ⟨n, hn⟩ := (eventually_lt_of_lt_liminf hc
    (isBoundedUnder_of_eventually_ge (a := 0) <|
      Eventually.of_forall fun _ => (twoState.distance_mem_unitInterval _).1)).exists
  exact hn.not_ge ((twoState.distance_antitone (Nat.zero_le _)).trans_eq distance_zero)

private theorem not_product : ¬ PeresProductCondition (fun _ => twoState) := by
  intro h
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds h.2.2
