/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.GameTree.DeeperSearchCanBeWorse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# When searching deeper makes the choice worse: tests

Four laws of the leaves, each won with probability `p = (√5 - 1) / 2` truly and as judged, given by
the probabilities of (won, won), (won, lost), (lost, won) and (lost, lost):

* `p - 1/20, 1/20, 1/20, 19/20 - p`: the error is `1/10` at the leaves, then
  `(√5 - 21/20) / 10` after one level of search;
* `p, 0, 0, 1 - p`: a perfect evaluation, which stays perfect;
* `p^2, p (1 - p), p (1 - p), (1 - p)^2`: an evaluation independent of the true value, with the
  error `2 √5 - 4` at every depth;
* `p - 3/10, 3/10, 3/10, 7/10 - p`: an error `3/5` above `2 √5 - 4`, which decreases.
-/

namespace CSLibExtTest.Algorithms.Lean.GameTreeTests.DeeperSearchCanBeWorseTests

open MeasureTheory Filter Topology Cslib.Algorithms.Lean.DeeperSearch

-- The measure on pairs of values with masses `w z` for nonnegative weights.
private noncomputable def pairLaw (w : Bool × Bool → ℝ) : Measure (Bool × Bool) :=
  ∑ z, ENNReal.ofReal (w z) • Measure.dirac z

-- The mass of a set under `pairLaw w`, for nonnegative masses.
private theorem pairLaw_real {w : Bool × Bool → ℝ} (hw : ∀ z, 0 ≤ w z) (S : Set (Bool × Bool))
    [DecidablePred (· ∈ S)] : (pairLaw w).real S = ∑ z, if z ∈ S then w z else 0 := by
  have h : (pairLaw w) S = ∑ z, ENNReal.ofReal (w z) * S.indicator 1 z := by
    simp [pairLaw, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [measureReal_def, h, ENNReal.toReal_sum fun z _ => by
    by_cases hz : z ∈ S <;> simp [hz]]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ S
  · simp [hz, ENNReal.toReal_ofReal (hw z)]
  · simp [hz]

-- `pairLaw w` is a probability measure when the masses are nonnegative and sum to `1`.
private theorem isProbabilityMeasure_pairLaw {w : Bool × Bool → ℝ} (hw : ∀ z, 0 ≤ w z)
    (h1 : ∑ z, w z = 1) : IsProbabilityMeasure (pairLaw w) := by
  classical
  rw [isProbabilityMeasure_iff_real, pairLaw_real hw]
  simpa using h1

-- The square of `√5`.
private theorem sq_sqrt5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

-- A lower bound of `√5`.
private theorem two_lt_sqrt5 : (2 : ℝ) < √5 := by nlinarith [Real.sqrt_nonneg 5, sq_sqrt5]

-- An upper bound of `√5`.
private theorem sqrt5_lt : √5 < (9 / 4 : ℝ) := by nlinarith [Real.sqrt_nonneg 5, sq_sqrt5]

/-! ### An error `1/10` at the leaves -/

-- The masses `p - 1/20, 1/20, 1/20, 19/20 - p`.
private noncomputable def wA : Bool × Bool → ℝ := fun z =>
  if z = (true, true) then (√5 - 1) / 2 - 1 / 20 else if z = (false, false) then
    19 / 20 - (√5 - 1) / 2 else 1 / 20

-- The masses are nonnegative.
private theorem wA_nonneg : ∀ z, 0 ≤ wA z := fun z => by
  have := two_lt_sqrt5
  have := sqrt5_lt
  unfold wA
  split_ifs <;> linarith

-- They define a probability law.
private theorem isProbabilityMeasure_A : IsProbabilityMeasure (pairLaw wA) :=
  isProbabilityMeasure_pairLaw wA_nonneg (by simp [Fintype.sum_prod_type, wA]; ring)

-- A leaf is truly won with probability `p`.
private theorem A_fst : (pairLaw wA).real {z | z.1 = true} = (√5 - 1) / 2 := by
  classical
  rw [pairLaw_real wA_nonneg]
  simp [Fintype.sum_prod_type, wA]

-- A leaf is judged won with probability `p`.
private theorem A_snd : (pairLaw wA).real {z | z.2 = true} = (√5 - 1) / 2 := by
  classical
  rw [pairLaw_real wA_nonneg]
  simp [Fintype.sum_prod_type, wA]

-- The error at the leaves is `1/10`.
private theorem A_error_zero : rootError (pairLaw wA) 0 = 1 / 10 := by
  classical
  have := isProbabilityMeasure_A
  rw [rootError, rootLaw_zero, pairLaw_real wA_nonneg]
  simp [Fintype.sum_prod_type, wA]
  norm_num

-- One level of search: the error becomes `(1/10) (√5 - 1 - 1/20)`.
example : rootError (pairLaw wA) 1 = (√5 - 21 / 20) / 10 := by
  have := isProbabilityMeasure_A
  rw [(rootLaw_succ_and_rootError_succ _ A_fst A_snd 0).2.2.2, A_error_zero]
  ring

-- Two levels of search.
example : rootError (pairLaw wA) 2 =
    (√5 - 21 / 20) / 10 * (√5 - 1 - (√5 - 21 / 20) / 20) := by
  have := isProbabilityMeasure_A
  rw [(rootLaw_succ_and_rootError_succ _ A_fst A_snd 1).2.2.2,
    (rootLaw_succ_and_rootError_succ _ A_fst A_snd 0).2.2.2, A_error_zero]
  ring

-- The error increases to `2 √5 - 4`, and the chosen move gets worse, tending to `1 - p`.
example : StrictMono (rootError (pairLaw wA)) ∧
    Tendsto (rootError (pairLaw wA)) atTop (𝓝 (2 * √5 - 4)) ∧
    StrictAnti (chosenWinProb (pairLaw wA)) ∧
    Tendsto (chosenWinProb (pairLaw wA)) atTop (𝓝 (1 - (√5 - 1) / 2)) := by
  have := isProbabilityMeasure_A
  have h0 : 0 < rootError (pairLaw wA) 0 := by rw [A_error_zero]; norm_num
  have hlt : rootError (pairLaw wA) 0 < 2 * √5 - 4 := by
    rw [A_error_zero]
    have h : (21 / 10 : ℝ) < √5 := by nlinarith [Real.sqrt_nonneg 5, sq_sqrt5]
    linarith
  obtain ⟨hm, ht⟩ := (rootError_tendsto _ A_fst A_snd).2.1 h0 hlt
  obtain ⟨hm', ht'⟩ := (chosenWinProb_eq_and_tendsto _ A_fst A_snd).2.2 h0 hlt
  exact ⟨hm, ht, hm', ht'⟩

-- A search of depth `0`: the chosen move wins with probability `p - 1/20`.
example : chosenWinProb (pairLaw wA) 0 = (√5 - 1) / 2 - 1 / 20 := by
  have := isProbabilityMeasure_A
  rw [(chosenWinProb_eq_and_tendsto _ A_fst A_snd).1, A_error_zero]
  ring

/-! ### A perfect evaluation -/

-- The masses `p, 0, 0, 1 - p`.
private noncomputable def wB : Bool × Bool → ℝ := fun z =>
  if z = (true, true) then (√5 - 1) / 2 else if z = (false, false) then 1 - (√5 - 1) / 2 else 0

-- The masses are nonnegative.
private theorem wB_nonneg : ∀ z, 0 ≤ wB z := fun z => by
  have := two_lt_sqrt5
  have := sqrt5_lt
  unfold wB
  split_ifs <;> linarith

-- A perfect evaluation stays perfect at every depth, and the chosen move wins with probability
-- `p`.
example : (∀ d, rootError (pairLaw wB) d = 0) ∧
    ∀ d, chosenWinProb (pairLaw wB) d = (√5 - 1) / 2 := by
  classical
  have := isProbabilityMeasure_pairLaw wB_nonneg (by simp [Fintype.sum_prod_type, wB])
  have h1 : (pairLaw wB).real {z | z.1 = true} = (√5 - 1) / 2 := by
    rw [pairLaw_real wB_nonneg]
    simp [Fintype.sum_prod_type, wB]
  have h2 : (pairLaw wB).real {z | z.2 = true} = (√5 - 1) / 2 := by
    rw [pairLaw_real wB_nonneg]
    simp [Fintype.sum_prod_type, wB]
  have h0 : rootError (pairLaw wB) 0 = 0 := by
    rw [rootError, rootLaw_zero, pairLaw_real wB_nonneg]
    simp [Fintype.sum_prod_type, wB]
  have he := (rootError_tendsto _ h1 h2).1 h0
  refine ⟨he, fun d => ?_⟩
  rw [(chosenWinProb_eq_and_tendsto _ h1 h2).1, he]
  ring

/-! ### An evaluation independent of the true value -/

-- The masses `p^2, p (1 - p), p (1 - p), (1 - p)^2`.
private noncomputable def wC : Bool × Bool → ℝ := fun z =>
  (if z.1 then (√5 - 1) / 2 else 1 - (√5 - 1) / 2) *
    (if z.2 then (√5 - 1) / 2 else 1 - (√5 - 1) / 2)

-- The masses are nonnegative.
private theorem wC_nonneg : ∀ z, 0 ≤ wC z := fun z => by
  have := two_lt_sqrt5
  have := sqrt5_lt
  unfold wC
  apply mul_nonneg <;> split_ifs <;> linarith

-- With an evaluation independent of the true value the error is `2 √5 - 4` at every depth, and the
-- chosen move wins with probability `1 - p`, as a move chosen without looking.
example : (∀ d, rootError (pairLaw wC) d = 2 * √5 - 4) ∧
    ∀ d, chosenWinProb (pairLaw wC) d = 1 - (√5 - 1) / 2 := by
  classical
  have h5 := sq_sqrt5
  have := isProbabilityMeasure_pairLaw wC_nonneg (by simp [Fintype.sum_prod_type, wC]; ring)
  have h1 : (pairLaw wC).real {z | z.1 = true} = (√5 - 1) / 2 := by
    rw [pairLaw_real wC_nonneg]
    simp [Fintype.sum_prod_type, wC]
    ring
  have h2 : (pairLaw wC).real {z | z.2 = true} = (√5 - 1) / 2 := by
    rw [pairLaw_real wC_nonneg]
    simp [Fintype.sum_prod_type, wC]
    ring
  have h0 : rootError (pairLaw wC) 0 = 2 * √5 - 4 := by
    rw [rootError, rootLaw_zero, pairLaw_real wC_nonneg]
    simp [Fintype.sum_prod_type, wC]
    linear_combination (-1 / 2 : ℝ) * h5
  have he := (rootError_tendsto _ h1 h2).2.2.1 h0
  refine ⟨he, fun d => ?_⟩
  rw [(chosenWinProb_eq_and_tendsto _ h1 h2).1, he]
  ring

/-! ### An error above the limit -/

-- The masses `p - 3/10, 3/10, 3/10, 7/10 - p`.
private noncomputable def wD : Bool × Bool → ℝ := fun z =>
  if z = (true, true) then (√5 - 1) / 2 - 3 / 10 else if z = (false, false) then
    7 / 10 - (√5 - 1) / 2 else 3 / 10

-- The masses are nonnegative.
private theorem wD_nonneg : ∀ z, 0 ≤ wD z := fun z => by
  have := two_lt_sqrt5
  have := sqrt5_lt
  unfold wD
  split_ifs <;> linarith

-- An error `3/5` above `2 √5 - 4` decreases strictly to `2 √5 - 4`.
example : StrictAnti (rootError (pairLaw wD)) ∧
    Tendsto (rootError (pairLaw wD)) atTop (𝓝 (2 * √5 - 4)) := by
  classical
  have := isProbabilityMeasure_pairLaw wD_nonneg (by simp [Fintype.sum_prod_type, wD]; ring)
  have h1 : (pairLaw wD).real {z | z.1 = true} = (√5 - 1) / 2 := by
    rw [pairLaw_real wD_nonneg]
    simp [Fintype.sum_prod_type, wD]
  have h2 : (pairLaw wD).real {z | z.2 = true} = (√5 - 1) / 2 := by
    rw [pairLaw_real wD_nonneg]
    simp [Fintype.sum_prod_type, wD]
  have h0 : 2 * √5 - 4 < rootError (pairLaw wD) 0 := by
    rw [rootError, rootLaw_zero, pairLaw_real wD_nonneg]
    simp [Fintype.sum_prod_type, wD]
    have := sqrt5_lt
    linarith
  exact (rootError_tendsto _ h1 h2).2.2.2 h0

end CSLibExtTest.Algorithms.Lean.GameTreeTests.DeeperSearchCanBeWorseTests
