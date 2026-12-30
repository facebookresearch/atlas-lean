/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnsignedTranslocationDistanceMemNP

/-!
# UNSIGNED TRANSLOCATION DISTANCE NP membership tests

The tests decide an identical-genome instance with bound `0` (up to chromosome reversal and order),
a one-step prefix-prefix translocation instance with bounds `1` and `0`, a one-step prefix-suffix
translocation instance with bound `1`, an infeasible single-chromosome instance, malformed
instances (a zero gene, an empty chromosome, a duplicate gene, and different gene multisets), and
an undecodable bit string, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnsignedTranslocationDistanceMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnsignedTranslocationDistance

-- Identical genomes up to chromosome reversal and reordering are feasible with `K = 0`.
private def identicalInst : UnsignedTranslocationDistanceInstance :=
  ([[1, 2], [3, 4]], [[4, 3], [1, 2]], 0)

private theorem identicalInst_accepted :
    unsignedTranslocationDistanceDec (bitEncode identicalInst) = true := by
  classical
  simp only [unsignedTranslocationDistanceDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, by decide, by decide⟩, 0, le_rfl, fun _ => [[1, 2], [3, 4]], rfl,
    fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
  constructor
  · intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · exact ⟨[1, 2], by simp [identicalInst], Or.inl rfl⟩
    · exact ⟨[4, 3], by simp [identicalInst], Or.inr rfl⟩
  · intro Y hY
    simp only [identicalInst, List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl
    · exact ⟨[3, 4], by simp, Or.inr rfl⟩
    · exact ⟨[1, 2], by simp, Or.inl rfl⟩

-- One prefix-prefix translocation turns `[[1, 2], [3, 4]]` into `[[1, 4], [3, 2]]`.
private def ppInst : UnsignedTranslocationDistanceInstance :=
  ([[1, 2], [3, 4]], [[1, 4], [3, 2]], 1)

private theorem ppInst_accepted :
    unsignedTranslocationDistanceDec (bitEncode ppInst) = true := by
  classical
  simp only [unsignedTranslocationDistanceDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, by decide, by decide⟩, 1, le_rfl,
    fun s => if s = 0 then [[1, 2], [3, 4]] else [[1, 4], [3, 2]], rfl, ?_, ?_⟩
  · intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, [1], [2], [3], [4],
      by decide, by decide, by decide, by decide, rfl, rfl, Or.inl rfl⟩
  · constructor
    · intro X hX; exact ⟨X, hX, Or.inl rfl⟩
    · intro Y hY; exact ⟨Y, hY, Or.inl rfl⟩

-- The same genomes are rejected when `K = 0`.
private def ppZeroInst : UnsignedTranslocationDistanceInstance :=
  ([[1, 2], [3, 4]], [[1, 4], [3, 2]], 0)

private theorem ppZeroInst_rejected :
    unsignedTranslocationDistanceDec (bitEncode ppZeroInst) = false := by
  classical
  simp only [unsignedTranslocationDistanceDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, t, ht, G, hG0, -, hid⟩
  have ht0 : t = 0 := Nat.le_zero.mp ht
  subst ht0
  rw [hG0] at hid
  obtain ⟨Y, hY, hci⟩ := hid.1 [1, 2] (by simp [ppZeroInst])
  simp only [ppZeroInst, List.mem_cons, List.not_mem_nil, or_false] at hY
  rcases hY with rfl | rfl <;> rcases hci with h | h <;> simp at h

-- One prefix-suffix translocation turns `[[1, 2], [3, 4]]` into `[[1, 3], [2, 4]]`.
example : unsignedTranslocationDistanceDec
    (bitEncode (([[1, 2], [3, 4]], [[1, 3], [2, 4]], 1) :
      UnsignedTranslocationDistanceInstance)) = true := by
  classical
  simp only [unsignedTranslocationDistanceDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, by decide, by decide⟩, 1, le_rfl,
    fun s => if s = 0 then [[1, 2], [3, 4]] else [[1, 3], [2, 4]], rfl, ?_, ?_⟩
  · intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, [1], [2], [3], [4],
      by decide, by decide, by decide, by decide, rfl, rfl, Or.inr rfl⟩
  · constructor
    · intro X hX; exact ⟨X, hX, Or.inl rfl⟩
    · intro Y hY; exact ⟨Y, hY, Or.inl rfl⟩

-- Single-chromosome genomes cannot undergo any translocation, so non-identical ones are rejected.
private def singleChromNo : UnsignedTranslocationDistanceInstance :=
  ([[1, 2, 3]], [[1, 3, 2]], 5)

private theorem singleChromNo_rejected :
    unsignedTranslocationDistanceDec (bitEncode singleChromNo) = false := by
  classical
  simp only [unsignedTranslocationDistanceDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, t, -, G, hG0, hstep, hid⟩
  cases t with
  | zero =>
    rw [hG0] at hid
    obtain ⟨Y, hY, hci⟩ := hid.1 [1, 2, 3] (by simp [singleChromNo])
    simp only [singleChromNo, List.mem_cons, List.not_mem_nil, or_false] at hY
    subst hY
    rcases hci with h | h <;> simp at h
  | succ t =>
    obtain ⟨i, j, hij, -⟩ := hG0 ▸ hstep 0 (Nat.zero_lt_succ t)
    exact hij (Fin.ext (by have := i.2; have := j.2; simp [singleChromNo] at *; omega))

-- Malformed instances: zero gene, empty chromosome, duplicate gene, and different gene multisets.
example : unsignedTranslocationDistanceDec
    (bitEncode (([[0, 1]], [[0, 1]], 0) : UnsignedTranslocationDistanceInstance)) = false := by
  classical
  simp [unsignedTranslocationDistanceDec, WellFormed]

example : unsignedTranslocationDistanceDec
    (bitEncode (([[], [1]], [[1]], 0) : UnsignedTranslocationDistanceInstance)) = false := by
  classical
  simp [unsignedTranslocationDistanceDec, WellFormed]

example : unsignedTranslocationDistanceDec
    (bitEncode (([[1, 1]], [[1, 1]], 0) : UnsignedTranslocationDistanceInstance)) = false := by
  classical
  simp [unsignedTranslocationDistanceDec, WellFormed]

example : unsignedTranslocationDistanceDec
    (bitEncode (([[1, 2]], [[1, 3]], 0) : UnsignedTranslocationDistanceInstance)) = false := by
  classical
  simp only [unsignedTranslocationDistanceDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, -, hperm⟩, -⟩
  have hmem : (2 : ℕ) ∈ [[1, 3]].flatten := hperm.subset (by decide)
  simp at hmem

-- An undecodable bit string is rejected.
example : unsignedTranslocationDistanceDec [true] = false := by
  have hd : bitDecode (α := UnsignedTranslocationDistanceInstance) [true] = none := rfl
  simp [unsignedTranslocationDistanceDec, hd]

-- Extract the polynomial-time verifier provided by NP membership.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode ppInst).length ∧
      R (bitEncode ppInst, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode ppZeroInst).length →
      R (bitEncode ppZeroInst, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := unsignedTranslocationDistance_mem_NP
  refine ⟨p, R, hR, (h _).mp ppInst_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode ppZeroInst, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [ppZeroInst_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.UnsignedTranslocationDistanceMemNP
