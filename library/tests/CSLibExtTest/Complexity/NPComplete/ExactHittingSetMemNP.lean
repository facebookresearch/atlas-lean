/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ExactHittingSetMemNP

/-!
# Karp's HITTING SET NP membership tests

The tests decide a yes-instance and a no-instance, and two raw inputs that write the number `2`
in two ways, `[false]` and `[false, true]`, which the binary decoder both reads as `2`: inside one
listed subset, which then repeats an entry and is rejected, and in two listed subsets, which `{2}`
meets once each. They extract the verifier that NP membership provides and check its answers on
the yes-instance and the no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.ExactHittingSetMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ExactHittingSet

-- `{0, 3}` meets each of `{0, 1}`, `{1, 3}`, `{2, 3}` and `{0, 2}` exactly once.
private def yes : ExactHittingSetInstance := (4, [[0, 1], [1, 3], [2, 3], [0, 2]])

private theorem yes_accepted : exactHittingSetDec (bitEncode yes) = true := by
  classical
  simp only [exactHittingSetDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed yes; decide, {0, 3}, by decide, by decide⟩

-- `{0}` forces `0` and `{1}` forces `1`, so `{0, 1}` would be met twice.
private def no : ExactHittingSetInstance := (2, [[0], [1], [0, 1]])

private theorem no_rejected : exactHittingSetDec (bitEncode no) = false := by
  classical
  simp only [exactHittingSetDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, W, -, hW⟩
  have h₀ := hW [0] (by simp [no])
  have h₁ := hW [1] (by simp [no])
  have h₀₁ := hW [0, 1] (by simp [no])
  by_cases a : 0 ∈ W <;> by_cases b : 1 ∈ W <;> simp_all

-- The number `2` written as `[false]` and as `[false, true]` inside one listed subset.
private def twiceInOne : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++ delimit (delimit [false] ++ delimit [false, true])

example : exactHittingSetDec twiceInOne = false := by
  classical
  have hd : bitDecode (α := ExactHittingSetInstance) twiceInOne = some (3, [[2, 2]]) := by
    decide
  simp only [exactHittingSetDec, hd, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact absurd (hw [2, 2] (by simp)).1 (by decide)

-- The same two codes in two listed subsets: `{2}` meets both.
private def twiceInTwo : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++ (delimit (delimit [false]) ++ delimit (delimit [false, true]))

example : exactHittingSetDec twiceInTwo = true := by
  classical
  have hd : bitDecode (α := ExactHittingSetInstance) twiceInTwo = some (3, [[2], [2]]) := by
    decide
  simp only [exactHittingSetDec, hd, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, {2}, by decide, by decide⟩

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yes).length ∧ R (bitEncode yes, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode no).length →
      R (bitEncode no, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := exactHittingSet_mem_NP
  refine ⟨p, R, hR, (h _).mp yes_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode no, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [no_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.ExactHittingSetMemNP
