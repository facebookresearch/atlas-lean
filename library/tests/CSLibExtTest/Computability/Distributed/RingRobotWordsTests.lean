/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Computability.Distributed.RingRobotWords
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Machine-like ring word tests

`false` is the vacant letter `F` and `true` the robot letter `R`.

* The word of length 58 with all exponents zero, `P_1 P_2 = R F` and `P_3 P_4 P_5 = R F F` is
  machine-like.
* A word with exponents `a_3 = 1`, `b_7 = 2` and the others zero, `P_1 P_2 = F R` and
  `P_3 P_4 P_5 = F F R`, is machine-like.
* Every machine-like word has exactly 42 robots.
* A word with no robot, of any length, is not machine-like.
* The word of length 58 above with its last letter changed to `F` is not machine-like.
* The word of length 58 above with `P_1 P_2` changed to `R R` is not machine-like.
-/

namespace CSLibExtTest.Distributed.RingRobotWords

open Cslib.Distributed.RingRobots

-- `B_3 R B_4 R B_5 R B_6 R B_7 R B_8 (R F) (R F F) R F R`.
private def shortest : List Bool :=
  [false, true, true, true, false, true,
    false, true, true, true, true, false, true,
    false, true, true, true, true, true, false, true,
    false, true, true, true, true, true, true, false, true,
    false, true, true, true, true, true, true, true, false, true,
    false, true, true, true, true, true, true, true, true, false,
    true, false, true, false, false, true, false, true]

-- `B_3 F R B_4 R B_5 R B_6 R B_7 R F F B_8 (F R) (F F R) R F R`.
private def withGaps : List Bool :=
  [false, true, true, true, false, false, true,
    false, true, true, true, true, false, true,
    false, true, true, true, true, true, false, true,
    false, true, true, true, true, true, true, false, true,
    false, true, true, true, true, true, true, true, false, true, false, false,
    false, true, true, true, true, true, true, true, true, false,
    false, true, false, false, true, true, false, true]

/-- With all exponents zero, `P_1 P_2 = R F` and `P_3 P_4 P_5 = R F F`, the word is machine-like. -/
example : IsMachineLikeWord shortest :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, 0, 0, by decide⟩

/-- With `a_3 = 1`, `b_7 = 2`, the other exponents zero, `P_1 P_2 = F R` and `P_3 P_4 P_5 = F F R`,
the word is machine-like. -/
example : IsMachineLikeWord withGaps :=
  ⟨fun i ↦ if i = 0 then 1 else 0, fun i ↦ if i = 4 then 2 else 0, 1, 2, by decide⟩

/-- Every machine-like word has exactly 42 robots. -/
private theorem count_true_of_isMachineLikeWord {w : List Bool} (hw : IsMachineLikeWord w) :
    w.count true = 42 := by
  obtain ⟨a, b, p, q, rfl⟩ := hw
  fin_cases p <;> fin_cases q <;>
    simp [List.ofFn_succ, List.count_append, List.count_replicate]

/-- A word with no robot is not machine-like, whatever its length. -/
example (n : ℕ) : ¬ IsMachineLikeWord (List.replicate n false) := by
  rintro ⟨a, b, p, q, h⟩
  have hmem : true ∈ List.replicate n false := by
    rw [h]
    simp
  simp at hmem

/-- The word `shortest` with its last letter changed to `F` is not machine-like. -/
example : ¬ IsMachineLikeWord (shortest.dropLast ++ [false]) := by
  rintro ⟨a, b, p, q, h⟩
  have h' := congrArg List.getLast? h
  rw [List.getLast?_append, List.getLast?_append] at h'
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or] at h'
  exact Bool.false_ne_true (Option.some.inj h')

/-- The word `shortest` with `P_1 P_2` changed from `R F` to `R R` is not machine-like. -/
example : ¬ IsMachineLikeWord (shortest.set 51 true) := by
  intro h
  have hc := count_true_of_isMachineLikeWord h
  revert hc
  decide

end CSLibExtTest.Distributed.RingRobotWords
