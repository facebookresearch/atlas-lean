/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumCoverageMemNP

/-!
# MAXIMUM COVERAGE NP membership tests

The tests decide an instance where two subsets cover three elements, the same subsets with a
budget of one subset, and an instance whose only subset writes one number in two ways, and they
extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumCoverageMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumCoverage

-- The subsets `{0, 1}`, `{1, 2}` and `{3}` of `{0, 1, 2, 3}`: the first two cover three elements.
private abbrev two : MaximumCoverageInstance := (4, [[0, 1], [1, 2], [3]], 2, 3)

private theorem two_accepted : maximumCoverageDec (bitEncode two) = true := by
  simp only [maximumCoverageDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, [[0, 1], [1, 2]], by decide, by decide, [0, 1, 2],
    by decide, by decide, by decide⟩

-- The same subsets with a budget of one subset: no subset has three elements.
private abbrev one : MaximumCoverageInstance := (4, [[0, 1], [1, 2], [3]], 1, 3)

private theorem one_rejected : maximumCoverageDec (bitEncode one) = false := by
  simp only [maximumCoverageDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, T, hT, hK, C, hC, hM, hcov⟩
  have hs : ∀ s ∈ T, s.length ≤ 2 := fun s hs => by
    have : ∀ s ∈ ([[0, 1], [1, 2], [3]] : List (List ℕ)), s.length ≤ 2 := by decide
    exact this s (hT.subset hs)
  have hTl : T.flatten.length ≤ 2 := by
    change T.length ≤ 1 at hK
    match T, hs, hK with
    | [], _, _ => simp
    | [s], hs, _ => simpa using hs s (by simp)
    | _ :: _ :: _, _, hK => simp at hK
  have hCl : C.length ≤ T.flatten.length := by
    refine (List.subperm_of_subset hC fun x hx => ?_).length_le
    obtain ⟨-, s, hs', hxs⟩ := hcov x hx
    exact List.mem_flatten.mpr ⟨s, hs', hxs⟩
  change 3 ≤ C.length at hM
  omega

-- An instance whose only subset writes `5` twice, as the canonical payload `[true, false, true]`
-- and as `[true, false]`, which also decodes to `5`: the subset repeats an element.
private def twice : List Bool :=
  delimit [false, true, true] ++ (delimit (delimit (delimit [true, false, true] ++
    delimit [true, false])) ++ (delimit [true] ++ [true]))

private theorem decode_twice :
    bitDecode (α := MaximumCoverageInstance) twice = some (6, [[5, 5]], 1, 1) := by
  decide

private theorem twice_rejected : maximumCoverageDec twice = false := by
  simp only [maximumCoverageDec, decode_twice, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact absurd (hw [5, 5] (by simp)).1 (by decide)

-- Of the three instances, the verifier that NP membership provides accepts a certificate within
-- the bound exactly on the first.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∀ x ∈ [bitEncode two, bitEncode one, twice],
      (∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ↔ x = bitEncode two := by
  obtain ⟨p, R, hR, h⟩ := maximumCoverage_mem_NP
  refine ⟨p, R, hR, fun x hx => (h x).symm.trans ?_⟩
  have hdec (y : List Bool) (hy : y = bitEncode two) :
      bitDecode (α := MaximumCoverageInstance) y = some two := by
    rw [hy, bitDecode_bitEncode]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · simp [two_accepted]
  · rw [one_rejected]
    exact ⟨fun h' => absurd h' Bool.false_ne_true, fun hy => by
      simpa [bitDecode_bitEncode] using hdec _ hy⟩
  · rw [twice_rejected]
    exact ⟨fun h' => absurd h' Bool.false_ne_true, fun hy => by
      simpa [decode_twice] using hdec _ hy⟩

end CSLibExtTest.Complexity.NPComplete.MaximumCoverageMemNP
