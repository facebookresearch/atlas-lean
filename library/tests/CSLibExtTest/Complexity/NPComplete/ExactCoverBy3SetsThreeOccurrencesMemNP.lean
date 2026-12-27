/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsThreeOccurrencesMemNP

/-!
# EXACT COVER BY 3-SETS with at most three occurrences per element: NP membership tests

The tests decide an instance with an exact cover that leaves one member unused, the instance
with `q = 0` and no members, and an instance with `q = 1` and no members, and they extract the
verifier that NP membership provides. They follow
`CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, whose verifier-extraction
example the last example adapts.
-/

namespace CSLibExtTest.Complexity.NPComplete.ExactCoverBy3SetsThreeOccurrencesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3SetsThreeOccurrences
open MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets (ExactCoverBy3SetsInstance)

-- `X = {0, …, 5}`; the members `{0, 1, 3}` and `{2, 4, 5}` cover `X` exactly, and `{1, 2, 4}`
-- is left out.
private abbrev covered : ExactCoverBy3SetsInstance := (2, [[0, 1, 3], [1, 2, 4], [2, 4, 5]])

-- Every number below `6` lies in exactly one of `{0, 1, 3}` and `{2, 4, 5}`.
private theorem cover_unique (x : ℕ) (hx : x < 6) :
    ∃! s ∈ ([[0, 1, 3], [2, 4, 5]] : List (List ℕ)), x ∈ s := by
  have h : x ∈ [0, 1, 3] ∨ x ∈ [2, 4, 5] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  rcases h with h | h
  · refine ⟨[0, 1, 3], ⟨List.mem_cons_self, h⟩, fun t ⟨ht, hxt⟩ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht h
    rcases ht with rfl | rfl
    · rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxt
      omega
  · refine ⟨[2, 4, 5], ⟨by simp, h⟩, fun t ⟨ht, hxt⟩ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht h
    rcases ht with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxt
      omega
    · rfl

private theorem covered_accepted :
    exactCoverBy3SetsThreeOccurrencesDec (bitEncode covered) = true := by
  classical
  simp only [exactCoverBy3SetsThreeOccurrencesDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed ExactCoverBy3Sets.WellFormed; decide,
    [[0, 1, 3], [2, 4, 5]], by decide, fun x hx => cover_unique x hx⟩

-- With `q = 0` the universe is empty, and the empty subcollection covers it.
example : exactCoverBy3SetsThreeOccurrencesDec
    (bitEncode ((0, []) : ExactCoverBy3SetsInstance)) = true := by
  classical
  simp only [exactCoverBy3SetsThreeOccurrencesDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed ExactCoverBy3Sets.WellFormed; decide, [], List.Sublist.slnil,
    fun x hx => absurd hx (Nat.not_lt_zero x)⟩

-- With `q = 1` and no members, nothing covers `0`.
private abbrev uncovered : ExactCoverBy3SetsInstance := (1, [])

private theorem uncovered_rejected :
    exactCoverBy3SetsThreeOccurrencesDec (bitEncode uncovered) = false := by
  classical
  simp only [exactCoverBy3SetsThreeOccurrencesDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, sub, hsub, hcov⟩
  rw [List.sublist_nil.mp hsub] at hcov
  obtain ⟨s, ⟨hs, -⟩, -⟩ := hcov 0 (by decide)
  exact List.not_mem_nil hs

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode covered).length ∧
      R (bitEncode covered, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode uncovered).length →
      R (bitEncode uncovered, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := exactCoverBy3SetsThreeOccurrences_mem_NP
  refine ⟨p, R, hR, (h _).mp covered_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode uncovered, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [uncovered_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.ExactCoverBy3SetsThreeOccurrencesMemNP
