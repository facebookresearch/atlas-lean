/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThreeMemNP

/-!
# MINIMUM COVER with sets of size at most 3: NP membership tests

The tests decide the universe `{0, 1, 2, 3}` with the sets `{0, 1, 2}`, `{2, 3}` and `{3}`,
accepted with the bound `2`; the same universe with the sets `{0, 1}`, `{2}` and `{3}`, rejected
with the bound `2`, since no two of them cover four elements; and they extract the verifier that
NP membership provides.

The rejection enumerates the sublists of the sets, as `feasible_iff_sublists` of the test module
`CSLibExtTest.Complexity.NPComplete.MinimumCoverSetSizeAtMostThreeDefs` does, and the extraction
of the verifier follows the last example of
`CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumCoverSetSizeAtMostThreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.MinimumCoverSetSizeAtMostThree

-- The sets `{0, 1, 2}` and `{2, 3}` cover `{0, 1, 2, 3}`.
private def coverable : SetCover.SetCoverInstance := (4, [[0, 1, 2], [2, 3], [3]], 2)

-- No two of the sets `{0, 1}`, `{2}` and `{3}` cover `{0, 1, 2, 3}`.
private def uncoverable : SetCover.SetCoverInstance := (4, [[0, 1], [2], [3]], 2)

private theorem coverable_accepted :
    minimumCoverSetSizeAtMostThreeDec (bitEncode coverable) = true := by
  simp only [minimumCoverSetSizeAtMostThreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed SetCover.WellFormed coverable; decide, [[0, 1, 2], [2, 3]],
    by decide, by decide, by decide⟩

private theorem uncoverable_rejected :
    minimumCoverSetSizeAtMostThreeDec (bitEncode uncoverable) = false := by
  simp only [minimumCoverSetSizeAtMostThreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, sub, hsub, hlen, hcov⟩
  have key : ∀ sub ∈ ([[0, 1], [2], [3]] : List (List ℕ)).sublists, sub.length ≤ 2 →
      ¬ ∀ x < 4, ∃ s ∈ sub, x ∈ s := by
    decide
  exact key sub (List.mem_sublists.2 hsub) hlen hcov

example : ∃ (q : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ q.eval (bitEncode coverable).length ∧
      R (bitEncode coverable, w) = true) ∧
    (∀ w : List Bool, w.length ≤ q.eval (bitEncode uncoverable).length →
      R (bitEncode uncoverable, w) = false) := by
  obtain ⟨q, R, hR, h⟩ := minimumCoverSetSizeAtMostThree_mem_NP
  refine ⟨q, R, hR, (h _).mp coverable_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode uncoverable, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [uncoverable_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MinimumCoverSetSizeAtMostThreeMemNP
