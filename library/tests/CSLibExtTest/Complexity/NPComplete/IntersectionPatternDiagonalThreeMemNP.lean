/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IntersectionPatternDiagonalThreeMemNP

/-!
# INTERSECTION PATTERN with all diagonal entries 3: NP membership tests

The tests extract the verifier that NP membership provides. It accepts a short certificate for the
pattern `[[3, 1], [1, 3]]` and for the pattern `[[3, 2], [2, 3]]` written with each entry `2` in a
second way, and it rejects every short certificate for the pattern `[[3, 4], [4, 3]]`.

The patterns `[[3, 1], [1, 3]]` and `[[3, 4], [4, 3]]` and the arguments for them are copied from
the tests of `CSLibExt.Complexity.NPComplete.IntersectionPatternDiagonalThreeDefs`, and the
extraction of the verifier follows the tests of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.IntersectionPatternDiagonalThreeMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.IntersectionPattern (IntersectionPatternInstance)
open MetaMathlibExt.Complexity.NPComplete.IntersectionPatternDiagonalThree

-- The sets `{0, 1, 2}` and `{2, 3, 4}` realize the pattern `[[3, 1], [1, 3]]`.
private def yes : IntersectionPatternInstance := [[3, 1], [1, 3]]

private theorem yes_accepted : intersectionPatternDiagonalThreeDec (bitEncode yes) = true := by
  simp only [intersectionPatternDiagonalThreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold yes WellFormed IntersectionPattern.WellFormed; decide,
    fun k => if k.val = 0 then {0, 1, 2} else {2, 3, 4}, ?_⟩
  decide

-- Two three-element sets cannot share four elements.
private def no : IntersectionPatternInstance := [[3, 4], [4, 3]]

private theorem no_rejected : intersectionPatternDiagonalThreeDec (bitEncode no) = false := by
  simp only [intersectionPatternDiagonalThreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, C, hC⟩
  have h00 := hC ⟨0, by decide⟩ ⟨0, by decide⟩
  have h01 := hC ⟨0, by decide⟩ ⟨1, by decide⟩
  simp only [Finset.inter_self] at h00
  have := Finset.card_le_card (Finset.inter_subset_left (s₁ := C ⟨0, by decide⟩)
    (s₂ := C ⟨1, by decide⟩))
  simp_all [no]

-- The pattern `[[3, 2], [2, 3]]` with each entry `2` written as the bit string `[false]`, which
-- also decodes to `2`, in place of its canonical encoding `[false, true]`.
private def twoWays : List Bool :=
  delimit (delimit [true, true] ++ delimit [false]) ++
    delimit (delimit [false] ++ delimit [true, true])

example : twoWays ≠ bitEncode ([[3, 2], [2, 3]] : IntersectionPatternInstance) := by decide

private theorem decode_twoWays :
    bitDecode (α := IntersectionPatternInstance) twoWays = some [[3, 2], [2, 3]] := by
  decide

-- The sets `{0, 1, 2}` and `{1, 2, 3}` realize the pattern.
private theorem twoWays_accepted : intersectionPatternDiagonalThreeDec twoWays = true := by
  simp only [intersectionPatternDiagonalThreeDec, decode_twoWays, decide_eq_true_eq]
  refine ⟨by unfold WellFormed IntersectionPattern.WellFormed; decide,
    fun k => if k.val = 0 then {0, 1, 2} else {1, 2, 3}, ?_⟩
  decide

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yes).length ∧ R (bitEncode yes, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval twoWays.length ∧ R (twoWays, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode no).length →
      R (bitEncode no, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := intersectionPatternDiagonalThree_mem_NP
  refine ⟨p, R, hR, (h _).mp yes_accepted, (h _).mp twoWays_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode no, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [no_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.IntersectionPatternDiagonalThreeMemNP
