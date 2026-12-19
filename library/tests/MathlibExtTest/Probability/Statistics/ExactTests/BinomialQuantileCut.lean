/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.ExactTests.BinomialQuantileCut
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the quantile cut of a one-sided exact binomial test

With `n = 2` trials and the asymmetric success probability `p = 3 / 5`, the tails are
`P(X ≥ 1) = 1 - (2 / 5) ^ 2 = 21 / 25` and `P(X ≥ 2) = 9 / 25`. Hence the cut is `1` at level
`9 / 16`, `2` at level `1 / 3`, `0` at level `9 / 10`, and `0` (no admissible cut) at level `2`.
At level `9 / 16` the alternative level solves `1 - (1 - p') ^ 2 = 7 / 16`, so it is `1 / 4`.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Statistics.ExactTests.BinomialQuantileCut

open MeasureTheory ProbabilityTheory Set MathlibExt.Probability.Statistics.ExactTests

/-- The binomial upper tail `P(Bin(2, p) ≥ 1) = 1 - (1 - p) ^ 2`. -/
theorem binomTail_two_one (p : ℝ) : binomTail 2 1 p = 1 - (1 - p) ^ 2 := by
  rw [binomTail, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  norm_num
  ring

/-- The binomial upper tail `P(Bin(2, p) ≥ 2) = p ^ 2`. -/
theorem binomTail_two_two (p : ℝ) : binomTail 2 2 p = p ^ 2 := by
  simp [binomTail]

/-- At level `9 / 16` the cut for `Bin(2, 3 / 5)` is `1`, computed from the definition: the
tail at `1` is `21 / 25 ≥ 9 / 16` and the tail at `2` is `9 / 25 < 9 / 16`. -/
theorem cut_nine_sixteenths : binomQuantileCut 2 (3 / 5) (9 / 16) = 1 := by
  classical
  unfold binomQuantileCut
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by norm_num, fun _ => by rw [binomTail_two_one]; norm_num, fun q hq hq2 => ?_⟩
  interval_cases q
  rw [binomTail_two_two]
  norm_num

/-- The same cut through `binomQuantileCut_eq_of_le_of_lt`. -/
example : binomQuantileCut 2 (3 / 5) (9 / 16) = 1 :=
  binomQuantileCut_eq_of_le_of_lt (by norm_num) ⟨by norm_num, by norm_num⟩
    (by rw [binomTail_two_one]; norm_num) (by rw [binomTail_two_two]; norm_num)

/-- At level `9 / 16` the cut is not `2`, since `P(X ≥ 2) = 9 / 25 < 9 / 16`. -/
example : binomQuantileCut 2 (3 / 5) (9 / 16) ≠ 2 := by
  rw [cut_nine_sixteenths]
  norm_num

/-- At the lower level `1 / 3` the cut for `Bin(2, 3 / 5)` is `2`, since `9 / 25 ≥ 1 / 3`. -/
example : binomQuantileCut 2 (3 / 5) (1 / 3) = 2 := by
  classical
  unfold binomQuantileCut
  rw [Nat.findGreatest_eq_iff]
  refine ⟨le_rfl, fun _ => by rw [binomTail_two_two]; norm_num, fun q hq hq2 => ?_⟩
  omega

/-- The same cut through `binomQuantileCut_eq_of_le_of_lt`. -/
example : binomQuantileCut 2 (3 / 5) (1 / 3) = 2 :=
  binomQuantileCut_eq_of_le_of_lt (by norm_num) ⟨by norm_num, by norm_num⟩
    (by rw [binomTail_two_two]; norm_num) (by rw [binomTail_of_lt (by norm_num)]; norm_num)

/-- At the higher level `9 / 10` the cut for `Bin(2, 3 / 5)` is `0`, since `21 / 25 < 9 / 10`. -/
example : binomQuantileCut 2 (3 / 5) (9 / 10) = 0 :=
  binomQuantileCut_eq_of_le_of_lt (by norm_num) ⟨by norm_num, by norm_num⟩
    (by rw [binomTail_zero]; norm_num) (by rw [zero_add, binomTail_two_one]; norm_num)

/-- At level `2` no cut is admissible, and the cut takes the convention value `0`. -/
example : binomQuantileCut 2 (3 / 5) 2 = 0 := by
  classical
  unfold binomQuantileCut
  rw [Nat.findGreatest_eq_zero_iff]
  intro q hq hq2
  interval_cases q
  · rw [binomTail_two_one]
    norm_num
  · rw [binomTail_two_two]
    norm_num

/-- The cut `1` is the largest cut with tail at least `9 / 16`. -/
example : IsGreatest {q : ℕ | (9 / 16 : ℝ) ≤ binomTail 2 q (3 / 5)} 1 := by
  have h := isGreatest_binomQuantileCut (n := 2) (p := 3 / 5) (α := 9 / 16) (by norm_num)
    (by norm_num)
  rwa [cut_nine_sixteenths] at h

/-- One trial at `p = 1 / 3` reaches the cutoff `1` less often than two trials:
`1 / 3 ≤ 5 / 9`. -/
example : binomTail 1 1 (1 / 3) ≤ binomTail 2 1 (1 / 3) :=
  binomTail_mono_trials ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- The tails `P(Bin(1, 1 / 3) ≥ 1)` and `P(Bin(2, 1 / 3) ≥ 1)` are `1 / 3` and `5 / 9`. -/
example : binomTail 1 1 (1 / 3 : ℝ) = 1 / 3 ∧ binomTail 2 1 (1 / 3 : ℝ) = 5 / 9 := by
  refine ⟨by simp [binomTail], ?_⟩
  rw [binomTail_two_one]
  norm_num

/-- Three trials at `p' = 7 / 10 ≥ 3 / 5` reach the cut `1` computed for two trials at `3 / 5`
with probability at least `9 / 16`. -/
example : (9 / 16 : ℝ) ≤ binomTail 3 (binomQuantileCut 2 (3 / 5) (9 / 16)) (7 / 10) :=
  le_binomTail_binomQuantileCut_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Validity: `X ~ Bin(3, 7 / 10)` is less than that cut with probability at most `7 / 16`. -/
example : (binomial 3 ⟨7 / 10, by norm_num, by norm_num⟩).real
    {j | j < binomQuantileCut 2 (3 / 5) (9 / 16)} ≤ 1 - 9 / 16 :=
  measureReal_lt_binomQuantileCut_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    HasLaw.id

/-- At level `9 / 16` the alternative level for `Bin(2, 3 / 5)` is `1 / 4`, computed from the
definition: the Clopper–Pearson lower endpoint at cut `1` and level `2 (1 - 9 / 16) = 7 / 8` solves
`1 - (1 - p') ^ 2 = 7 / 16`. -/
theorem altLevel_nine_sixteenths : binomAltLevel 2 (3 / 5) (9 / 16) = 1 / 4 := by
  unfold binomAltLevel
  rw [cut_nine_sixteenths]
  exact clopperPearsonLower_eq_of_binomTail_eq le_rfl (by norm_num) ⟨by norm_num, by norm_num⟩
    (by rw [binomTail_two_one]; norm_num)

/-- The same value through `eq_binomAltLevel_of_binomTail_eq`. -/
example : binomAltLevel 2 (3 / 5) (9 / 16) = 1 / 4 :=
  (eq_binomAltLevel_of_binomTail_eq (by rw [cut_nine_sixteenths]) ⟨by norm_num, by norm_num⟩
    (by rw [cut_nine_sixteenths, binomTail_two_one]; norm_num)).symm

/-- The alternative level is not `3 / 4`. -/
example : binomAltLevel 2 (3 / 5) (9 / 16) ≠ 3 / 4 := by
  rw [altLevel_nine_sixteenths]
  norm_num

/-- The alternative level `1 / 4` lies in `(0, 1)` and is at most `p = 3 / 5`. -/
example : binomAltLevel 2 (3 / 5) (9 / 16) ∈ Ioo (0 : ℝ) 1 ∧
    binomAltLevel 2 (3 / 5) (9 / 16) ≤ 3 / 5 :=
  ⟨binomAltLevel_mem_Ioo (by norm_num) (by norm_num) (by rw [cut_nine_sixteenths]),
    binomAltLevel_le (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩⟩

/-- At the alternative level the cut is reached with probability exactly `7 / 16`. -/
example : binomTail 2 (binomQuantileCut 2 (3 / 5) (9 / 16)) (binomAltLevel 2 (3 / 5) (9 / 16)) =
    7 / 16 := by
  rw [binomTail_binomAltLevel (by norm_num) (by norm_num) (by rw [cut_nine_sixteenths])]
  norm_num

/-- Under the alternative level, at `p' = 1 / 5`, the cut is reached with probability
`1 - (4 / 5) ^ 2 = 9 / 25 < 7 / 16`. -/
example : binomTail 2 (binomQuantileCut 2 (3 / 5) (9 / 16)) (1 / 5) < 1 - 9 / 16 :=
  binomTail_lt_of_lt_binomAltLevel (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
    (by rw [altLevel_nine_sixteenths]; norm_num)

end MathlibExtTest.Probability.Statistics.ExactTests.BinomialQuantileCut
