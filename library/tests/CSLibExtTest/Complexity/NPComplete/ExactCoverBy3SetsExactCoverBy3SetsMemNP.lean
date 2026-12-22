/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsExactCoverBy3SetsMemNP

/-!
# Tests for EXACT COVER BY 3-SETS membership in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.ExactCoverBy3SetsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

private def cover : ExactCoverBy3SetsInstance :=
  (2, [[0, 1, 2], [0, 2, 4], [0, 1, 2], [3, 4, 5]])

private theorem uniqueCoveringTriple {x : ℕ} {a b : List ℕ}
    (h : (x ∈ a ∧ x ∉ b) ∨ (x ∈ b ∧ x ∉ a)) :
    ∃! s ∈ [a, b], x ∈ s := by
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · refine ⟨a, ⟨by simp, ha⟩, fun s hs => ?_⟩
    rcases (by simpa using hs.1 : s = a ∨ s = b) with hsa | hsb
    · exact hsa
    · exact False.elim (hb (hsb ▸ hs.2))
  · refine ⟨b, ⟨by simp, hb⟩, fun s hs => ?_⟩
    rcases (by simpa using hs.1 : s = a ∨ s = b) with hsa | hsb
    · exact False.elim (ha (hsa ▸ hs.2))
    · exact hsb

private theorem coverFeasible : ExactCoverBy3SetsFeasible cover := by
  refine ⟨[[0, 1, 2], [3, 4, 5]], by decide, ?_⟩
  intro x hx
  have h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
    change x < 6 at hx
    omega
  apply uniqueCoveringTriple
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem coverWellFormed : WellFormed cover := by
  intro s hs
  simp only [cover, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  all_goals simp [cover, List.nodup_cons]

private theorem coverAccepted : exactCoverBy3SetsDec (bitEncode cover) = true := by
  simp [exactCoverBy3SetsDec, coverWellFormed, coverFeasible]

private def overlap : ExactCoverBy3SetsInstance :=
  (2, [[0, 1, 2], [2, 3, 4], [2, 4, 5]])

private theorem overlapRejected : exactCoverBy3SetsDec (bitEncode overlap) = false := by
  classical
  simp only [exactCoverBy3SetsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, sub, hsub, hc⟩
  obtain ⟨s, hs, _⟩ := hc 0 (by decide)
  obtain ⟨t, ht, _⟩ := hc 5 (by decide)
  have h₀ := hsub.subset hs.1
  have h₅ := hsub.subset ht.1
  have he₀ : s = [0, 1, 2] := by
    simp only [overlap, List.mem_cons, List.not_mem_nil, or_false] at h₀
    rcases h₀ with rfl | rfl | rfl
    · rfl
    · exact False.elim ((by decide : 0 ∉ ([2, 3, 4] : List ℕ)) hs.2)
    · exact False.elim ((by decide : 0 ∉ ([2, 4, 5] : List ℕ)) hs.2)
  have he₅ : t = [2, 4, 5] := by
    simp only [overlap, List.mem_cons, List.not_mem_nil, or_false] at h₅
    rcases h₅ with rfl | rfl | rfl
    · exact False.elim ((by decide : 5 ∉ ([0, 1, 2] : List ℕ)) ht.2)
    · exact False.elim ((by decide : 5 ∉ ([2, 3, 4] : List ℕ)) ht.2)
    · rfl
  obtain ⟨_, _, hu⟩ := hc 2 (by decide)
  have he := (hu s ⟨hs.1, by simp [he₀]⟩).trans (hu t ⟨ht.1, by simp [he₅]⟩).symm
  simp [he₀, he₅] at he

example : exactCoverBy3SetsDec [true] = false := rfl

example : exactCoverBy3SetsDec (delimit (bitEncode (2 : ℕ)) ++ delimit [true]) = false := rfl

example : exactCoverBy3SetsDec (delimit [false] ++ bitEncode cover.2) = true := by
  have h : bitDecode (α := ExactCoverBy3SetsInstance)
      (delimit [false] ++ bitEncode cover.2) = some cover := by decide
  simp [exactCoverBy3SetsDec, h, coverWellFormed, coverFeasible]

example : exactCoverBy3SetsDec (bitEncode ((1, [[0, 1, 2], [0, 1, 3]]) :
    ExactCoverBy3SetsInstance)) = false := by
  simp only [exactCoverBy3SetsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  intro h
  exact (by decide : ¬ (3 < 3)) ((h.1 [0, 1, 3] (by simp)).2.2 3 (by simp))

example : exactCoverBy3SetsDec (bitEncode ((1, [[0, 1, 2], [0, 1]]) :
    ExactCoverBy3SetsInstance)) = false := by
  simp only [exactCoverBy3SetsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  intro h
  exact (by decide : ¬ ([0, 1] : List ℕ).length = 3) ((h.1 [0, 1] (by simp)).1)

example : exactCoverBy3SetsDec (bitEncode ((1, [[0, 1, 2], [0, 0, 1]]) :
    ExactCoverBy3SetsInstance)) = false := by
  simp only [exactCoverBy3SetsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  intro h
  exact (by decide : ¬ ([0, 0, 1] : List ℕ).Nodup) ((h.1 [0, 0, 1] (by simp)).2.1)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode cover).length ∧
      R (bitEncode cover, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode overlap).length →
      R (bitEncode overlap, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := exactCoverBy3Sets_mem_NP
  refine ⟨p, R, hR, (h _).mp coverAccepted, ?_⟩
  intro w hw
  rw [Bool.eq_false_iff]
  intro ha
  simpa [overlapRejected] using (h (bitEncode overlap)).mpr ⟨w, hw, ha⟩

end CSLibExtTest.Complexity.NPComplete.ExactCoverBy3SetsMemNP
