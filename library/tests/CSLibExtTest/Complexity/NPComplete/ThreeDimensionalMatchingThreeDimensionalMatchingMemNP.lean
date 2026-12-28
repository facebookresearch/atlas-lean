/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeDimensionalMatchingThreeDimensionalMatchingMemNP

/-!
# Tests for 3-DIMENSIONAL MATCHING membership in NP

A two-element matching covers every coordinate. Further examples reject an out-of-range
triple, each missing coordinate, insufficient triples, and an undecodable input.
-/

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching

private def yesInstance : ThreeDimensionalMatchingInstance :=
  (2, [(0, 1, 0), (0, 0, 1), (1, 0, 1)])

private theorem yes_valid : WellFormed yesInstance ∧
    ThreeDimensionalMatchingFeasible yesInstance := by
  constructor
  · simp [WellFormed, yesInstance]
  · refine ⟨[(0, 1, 0), (1, 0, 1)], by decide, rfl, ?_, ?_, ?_⟩
    all_goals
      intro a ha
      have cases : a = 0 ∨ a = 1 := by change a < 2 at ha; omega
      rcases cases with rfl | rfl <;>
        simp only [ExistsUnique, List.mem_cons, List.not_mem_nil, or_false] <;>
        aesop

example : threeDimensionalMatchingDec (bitEncode yesInstance) = true := by
  classical
  simpa [threeDimensionalMatchingDec] using yes_valid

example : ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    ComplexityTheory.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode yesInstance).length ∧ R (bitEncode yesInstance, w)) ∧
    (∀ x w, w.length ≤ p.eval x.length → R (x, w) → threeDimensionalMatchingDec x) := by
  obtain ⟨p, R, hR, hs⟩ := threeDimensionalMatching_mem_NP
  refine ⟨p, R, hR, (hs _).mp ?_, fun x w hl hr => (hs x).mpr ⟨w, hl, hr⟩⟩
  classical
  simpa [threeDimensionalMatchingDec] using yes_valid

example : threeDimensionalMatchingDec
    (bitEncode ((2, [(0, 1, 0), (2, 0, 1)]) : ThreeDimensionalMatchingInstance)) = false := by
  classical
  simp [threeDimensionalMatchingDec, WellFormed]

example : threeDimensionalMatchingDec
    (bitEncode ((2, [(0, 0, 0)]) : ThreeDimensionalMatchingInstance)) = false := by
  classical
  simp only [threeDimensionalMatchingDec, bitDecode_bitEncode]
  apply decide_eq_false (fun h => ?_)
  obtain ⟨M, hs, hl, _⟩ := h.2
  have := hs.length_le
  simp only [List.length_singleton] at this
  omega

example : threeDimensionalMatchingDec [true] = false := by
  rfl

example : threeDimensionalMatchingDec
    (bitEncode ((2, [(0, 0, 0), (0, 1, 1)]) : ThreeDimensionalMatchingInstance)) = false := by
  classical
  simp only [threeDimensionalMatchingDec, bitDecode_bitEncode]
  apply decide_eq_false
  rintro ⟨_, M, hs, _, hx, _, _⟩
  obtain ⟨t, ht, _⟩ := hx 1 (by decide)
  have hm := hs.subset ht.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> simp at ht

example : threeDimensionalMatchingDec
    (bitEncode ((2, [(0, 0, 0), (1, 0, 1)]) : ThreeDimensionalMatchingInstance)) = false := by
  classical
  simp only [threeDimensionalMatchingDec, bitDecode_bitEncode]
  apply decide_eq_false
  rintro ⟨_, M, hs, _, _, hy, _⟩
  obtain ⟨t, ht, _⟩ := hy 1 (by decide)
  have hm := hs.subset ht.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> simp at ht

example : threeDimensionalMatchingDec
    (bitEncode ((2, [(0, 0, 0), (1, 1, 0)]) : ThreeDimensionalMatchingInstance)) = false := by
  classical
  simp only [threeDimensionalMatchingDec, bitDecode_bitEncode]
  apply decide_eq_false
  rintro ⟨_, M, hs, _, _, _, hz⟩
  obtain ⟨t, ht, _⟩ := hz 1 (by decide)
  have hm := hs.subset ht.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> simp at ht
