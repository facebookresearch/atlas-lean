/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Probability.RewindingBoundedAtoms
import CSLibExt.Crypto.Framework.Averaging

/-!
# Tests of PMF rewinding bounds

The examples instantiate
`WantedExt.Probability.RewindingBoundedAtoms.sq_sub_mul_le_winProb_rewind` with a fair
Boolean state, state-dependent challenge masses `2/3` and `1/3`, and independent answers
whose success probabilities are `3/4` and `4/5`. They compute both game probabilities
and exercise both conclusions, including the uniform-challenge specialization.

`CSLibExtTest.Probability.RewindingBoundedAtoms.challenges` and
`CSLibExtTest.Probability.RewindingBoundedAtoms.answers` specify these laws;
`CSLibExtTest.Probability.RewindingBoundedAtoms.challenges_mass`,
`CSLibExtTest.Probability.RewindingBoundedAtoms.answers_mass`, and
`CSLibExtTest.Probability.RewindingBoundedAtoms.answers_winProb` compute their probabilities.
`CSLibExtTest.Probability.RewindingBoundedAtoms.oneGame` and
`CSLibExtTest.Probability.RewindingBoundedAtoms.twoGame` sample one and two runs.

## Main results

* `CSLibExtTest.Probability.RewindingBoundedAtoms.biased_probs`: the biased games have
  success probabilities `23/30` and `4/15`.
* `CSLibExtTest.Probability.RewindingBoundedAtoms.uniform_probs`: the uniform games have
  success probabilities `31/40` and `3/10`.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  §19.1, Lemma 19.2 and Exercise 19.5(a), extended to state-dependent challenge laws by the
  bounded-atom conditioning argument.
-/

namespace CSLibExtTest.Probability.RewindingBoundedAtoms

open Cslib.Crypto.Framework Cslib.Probability.PMF
open scoped ENNReal NNReal

private noncomputable def challenges (s : Bool) : PMF Bool :=
  PMF.ofFintype (fun t => ((if t = s then 2 / 3 else 1 / 3 : ℝ≥0) : ℝ≥0∞)) (by
    rw [← ENNReal.coe_one, ← ENNReal.ofNNReal_finsetSum]
    congr 1
    cases s <;> norm_num [Fintype.sum_bool])

private theorem challenges_mass (s t : Bool) :
    (challenges s t).toReal = if t = s then 2 / 3 else 1 / 3 := by
  cases s <;> cases t <;> norm_num [challenges, PMF.ofFintype_apply]

private noncomputable def answers (s t : Bool) : PMF Bool :=
  PMF.ofFintype (fun a => ((if a then (if t = s then 3 / 4 else 4 / 5)
    else (if t = s then 1 / 4 else 1 / 5) : ℝ≥0) : ℝ≥0∞)) (by
      rw [← ENNReal.coe_one, ← ENNReal.ofNNReal_finsetSum]
      congr 1
      cases s <;> cases t <;> norm_num [Fintype.sum_bool])

private theorem answers_mass (s t a : Bool) :
    (answers s t a).toReal = if a then (if t = s then 3 / 4 else 4 / 5)
      else (if t = s then 1 / 4 else 1 / 5) := by
  cases s <;> cases t <;> cases a <;> norm_num [answers, PMF.ofFintype_apply]

private theorem answers_winProb (s t : Bool) :
    winProb (answers s t) = if t = s then 3 / 4 else 4 / 5 := by
  rw [winProb, answers_mass]
  rfl

private noncomputable def oneGame (C : Bool → PMF Bool)
    (answer : Bool → Bool → PMF Bool) : PMF Bool :=
  fairCoin.bind fun s => (C s).bind fun t => (answer s t).map id

private noncomputable def twoGame (C : Bool → PMF Bool)
    (answer : Bool → Bool → PMF Bool) : PMF Bool :=
  fairCoin.bind fun s => (C s).bind fun t => (C s).bind fun t' =>
    (answer s t).bind fun a => (answer s t').map fun a' => a && a' && decide (t ≠ t')

private theorem biased_probs :
    winProb (oneGame challenges answers) = 23 / 30 ∧
      winProb (twoGame challenges answers) = 4 / 15 := by
  norm_num [oneGame, twoGame, PMF.map, winProb_bind, tsum_fintype, Fintype.sum_bool,
    challenges_mass, answers_mass, answers_winProb, fairCoin, uniformOfFintype_apply]

example : (23 / 30 : ℝ) ^ 2 - (2 / 3) * (23 / 30) ≤ 4 / 15 ∧
    (23 / 30 : ℝ) ≤ 2 / 3 + Real.sqrt (4 / 15) := by
  have hκ : ∀ s t, (challenges s t).toReal ≤ (2 / 3 : ℝ) := by
    intro s t
    rw [challenges_mass]
    split_ifs <;> norm_num
  have h := WantedExt.Probability.RewindingBoundedAtoms.sq_sub_mul_le_winProb_rewind
    fairCoin challenges answers (fun _ _ a => a) (2 / 3) hκ
  change winProb (oneGame challenges answers) ^ 2 -
      (2 / 3) * winProb (oneGame challenges answers) ≤
        winProb (twoGame challenges answers) ∧
      winProb (oneGame challenges answers) ≤
        2 / 3 + Real.sqrt (winProb (twoGame challenges answers)) at h
  simpa only [biased_probs.1, biased_probs.2] using h

private theorem uniform_probs :
    winProb (oneGame (fun _ => fairCoin) answers) = 31 / 40 ∧
      winProb (twoGame (fun _ => fairCoin) answers) = 3 / 10 := by
  norm_num [oneGame, twoGame, PMF.map, winProb_bind, tsum_fintype, Fintype.sum_bool,
    answers_mass, answers_winProb, fairCoin, uniformOfFintype_apply]

example : (31 / 40 : ℝ) ^ 2 - (31 / 40) / 2 ≤ 3 / 10 ∧
    (31 / 40 : ℝ) ≤ 1 / 2 + Real.sqrt (3 / 10) := by
  have hκ : ∀ _ : Bool, ∀ t : Bool, (fairCoin t).toReal ≤ (1 / 2 : ℝ) := by
    intro s t
    norm_num [fairCoin, uniformOfFintype_apply]
  have h := WantedExt.Probability.RewindingBoundedAtoms.sq_sub_mul_le_winProb_rewind
    fairCoin (fun _ => fairCoin) answers (fun _ _ a => a) (1 / 2) hκ
  change winProb (oneGame (fun _ => fairCoin) answers) ^ 2 -
      (1 / 2) * winProb (oneGame (fun _ => fairCoin) answers) ≤
        winProb (twoGame (fun _ => fairCoin) answers) ∧
      winProb (oneGame (fun _ => fairCoin) answers) ≤
        1 / 2 + Real.sqrt (winProb (twoGame (fun _ => fairCoin) answers)) at h
  simpa only [uniform_probs.1, uniform_probs.2, div_eq_mul_inv, one_mul, mul_comm] using h

end CSLibExtTest.Probability.RewindingBoundedAtoms
