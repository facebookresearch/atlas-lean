/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SetSplittingSetSizeAtMostThreeMemNP

/-!
# SET SPLITTING with sets of size at most 3: NP membership tests

The tests decide an instance with a three-element set, the three edges of a triangle and a set with
a repeated entry, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.SetSplittingSetSizeAtMostThreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SetSplitting (SetSplittingInstance)
open MetaMathlibExt.Complexity.NPComplete.SetSplittingSetSizeAtMostThree

-- `S = {0, 1, 2, 3}` with the sets `{0, 1, 2}` and `{2, 3}`, both split by the part `{0, 3}`.
private def twoSets : SetSplittingInstance := (4, [[0, 1, 2], [2, 3]])

private theorem twoSets_accepted :
    setSplittingSetSizeAtMostThreeDec (bitEncode twoSets) = true := by
  classical
  simp only [setSplittingSetSizeAtMostThreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed MetaMathlibExt.Complexity.NPComplete.SetSplitting.WellFormed; decide,
    {0, 3}, by decide, by decide⟩

-- The three edges of a triangle: a part splitting all of them would two-color an odd cycle.
private def triangle : SetSplittingInstance := (3, [[0, 1], [1, 2], [0, 2]])

private theorem triangle_rejected :
    setSplittingSetSizeAtMostThreeDec (bitEncode triangle) = false := by
  classical
  simp only [setSplittingSetSizeAtMostThreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, -, h⟩
  simp only [triangle, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, exists_eq_or_imp, exists_eq_left] at h
  tauto

-- A repeated entry makes the instance malformed, although the part `{0}` splits the set.
example : setSplittingSetSizeAtMostThreeDec
    (bitEncode ((2, [[0, 0, 1]]) : SetSplittingInstance)) = false := by
  classical
  simp only [setSplittingSetSizeAtMostThreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨hw, -⟩, -⟩
  have := (hw [0, 0, 1] (by simp)).1
  simp at this

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode twoSets).length ∧
      R (bitEncode twoSets, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length →
      R (bitEncode triangle, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := setSplittingSetSizeAtMostThree_mem_NP
  refine ⟨p, R, hR, (h _).mp twoSets_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode triangle, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [triangle_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.SetSplittingSetSizeAtMostThreeMemNP
