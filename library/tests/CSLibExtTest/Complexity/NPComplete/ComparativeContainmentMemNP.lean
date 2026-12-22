/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ComparativeContainmentMemNP

/-!
# COMPARATIVE CONTAINMENT NP membership tests

The tests decide a yes-instance, a no-instance, the yes-instance with a weight written in a
noncanonical binary form, and a feasible instance with a repeated element, and they extract the
verifier that NP membership provides, which accepts both forms of the yes-instance, each with some
certificate within the polynomial bound, and rejects every certificate within that bound for the
no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.ComparativeContainmentMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ComparativeContainment

-- `X = {0, 1}`, `R = {({0, 1}, 2)}` and `S = {({0}, 1), ({1}, 1), (∅, 3)}`: `Y = {0}` gives
-- `1 ≤ 2`, while `Y = ∅` gives `5 > 2`.
private abbrev yes : ComparativeContainmentInstance :=
  (2, [([0, 1], 2)], [([0], 1), ([1], 1), ([], 3)])

private theorem yes_accepted : comparativeContainmentDec (bitEncode yes) = true := by
  classical
  have hw : WellFormed yes := by unfold WellFormed WeightedSubsetWellFormed; decide
  have hf : ComparativeContainmentFeasible yes := ⟨{0}, by decide⟩
  simp [comparativeContainmentDec, hw, hf]

-- `X = {0}`, `R = {({0}, 1)}` and `S = {(∅, 1), ({0}, 2)}`: `Y = ∅` gives `3 > 1` and `Y = {0}`
-- gives `2 > 1`.
private abbrev no : ComparativeContainmentInstance := (1, [([0], 1)], [([], 1), ([0], 2)])

private theorem no_rejected : comparativeContainmentDec (bitEncode no) = false := by
  classical
  have hf : ¬ ComparativeContainmentFeasible no := by
    unfold ComparativeContainmentFeasible; decide
  simp [comparativeContainmentDec, hf]

-- The bit string of `yes` with the weight `2` of the member of `R` written as the one bit
-- `false`, which the binary decoder also reads as `2`, instead of its canonical form.
private def yesRaw : List Bool :=
  delimit (bitEncode (2 : ℕ)) ++ (delimit (delimit (delimit (bitEncode [0, 1]) ++ [false])) ++
    bitEncode ([([0], 1), ([1], 1), ([], 3)] : List (List ℕ × ℕ)))

example : yesRaw ≠ bitEncode yes := by decide

private theorem yesRaw_accepted : comparativeContainmentDec yesRaw = true := by
  have hd : bitDecode (α := ComparativeContainmentInstance) yesRaw = some yes := by decide
  rw [← yes_accepted]
  simp [comparativeContainmentDec, hd]

-- A repeated element makes the instance malformed, although `Y = ∅` gives `0 ≤ 2`.
example : comparativeContainmentDec
    (bitEncode ((2, [([0, 0], 2)], []) : ComparativeContainmentInstance)) = false := by
  classical
  have hw : ¬ WellFormed ((2, [([0, 0], 2)], []) : ComparativeContainmentInstance) := by
    unfold WellFormed WeightedSubsetWellFormed; decide
  simp [comparativeContainmentDec, hw]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yes).length ∧ R (bitEncode yes, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval yesRaw.length ∧ R (yesRaw, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode no).length →
      R (bitEncode no, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := comparativeContainment_mem_NP
  refine ⟨p, R, hR, (h _).mp yes_accepted, (h _).mp yesRaw_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode no, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [no_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.ComparativeContainmentMemNP
