/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LongestCommonSubsequenceLongestCommonSubsequenceMemNP

/-!
# Tests for LONGEST COMMON SUBSEQUENCE membership in NP

Concrete instances exercise ordered subsequences, repeated bits, excessive bounds, malformed
encodings, noncanonical natural-number payloads, and empty collections. NP membership supplies
a polynomial-time verifier accepting a positive instance and rejecting every bounded certificate
for an order-sensitive negative instance.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), LONGEST COMMON
SUBSEQUENCE; D. Maier, "The complexity of some problems on subsequences and supersequences"
(1978).
-/

@[expose] public section

namespace CSLibExtTest.Complexity.NPComplete.LongestCommonSubsequenceLongestCommonSubsequenceMemNP

open MetaMathlibExt.Complexity.NPComplete.LongestCommonSubsequence
open MetaMathlibExt.BitstringEncoding

private def yesInstance : LongestCommonSubsequenceInstance :=
  ([[false, true, false, true], [true, false, true, false], [false, false, true, false]], 3)

private def orderInstance : LongestCommonSubsequenceInstance :=
  ([[false, true], [true, false]], 2)

private theorem yesFeasible : LongestCommonSubsequenceFeasible yesInstance :=
  ⟨[false, true, false], by decide, by decide⟩

private theorem yesAccepted : longestCommonSubsequenceDec (bitEncode yesInstance) = true := by
  classical
  simp only [longestCommonSubsequenceDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact yesFeasible

private theorem orderRejected : longestCommonSubsequenceDec (bitEncode orderInstance) = false := by
  classical
  simp only [longestCommonSubsequenceDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨w, hk, hs⟩
  have hsub := hs [false, true] (by simp [orderInstance])
  have he : w = [false, true] := hsub.eq_of_length_le (by simpa [orderInstance] using hk)
  subst w
  exact (by decide : ¬ ([false, true] : List Bool).Sublist [true, false])
    (hs [true, false] (by simp [orderInstance]))

example : longestCommonSubsequenceDec
    (bitEncode ([[false, false, true], [false, true, true]], 3)) = false := by
  classical
  simp only [longestCommonSubsequenceDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨w, hk, hs⟩
  have hsub := hs [false, false, true] (by simp)
  have he : w = [false, false, true] := hsub.eq_of_length_le (by simpa using hk)
  subst w
  exact (by decide : ¬ ([false, false, true] : List Bool).Sublist [false, true, true])
    (hs [false, true, true] (by simp))

example : longestCommonSubsequenceDec (bitEncode (yesInstance.1, 5)) = false := by
  classical
  simp only [longestCommonSubsequenceDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨w, hk, hs⟩
  have hlen := (hs [false, true, false, true] (by simp [yesInstance])).length_le
  simp only [List.length_cons, List.length_nil] at hlen
  omega

example : longestCommonSubsequenceDec [true] = false := rfl

example : longestCommonSubsequenceDec
    (delimit (delimit [true]) ++ Computability.encodeNat 1) = false := rfl

example : longestCommonSubsequenceDec
    (delimit (bitEncode yesInstance.1) ++ [false]) = true := by
  classical
  have hd : bitDecode (α := LongestCommonSubsequenceInstance)
      (delimit (bitEncode yesInstance.1) ++ [false]) = some (yesInstance.1, 2) := by decide
  simp only [longestCommonSubsequenceDec, hd, decide_eq_true_eq]
  exact ⟨[false, true], by decide, by decide⟩

example : longestCommonSubsequenceDec (bitEncode (([] : List (List Bool)), 257)) = true := by
  classical
  simp only [longestCommonSubsequenceDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨List.replicate 257 false, ?_, ?_⟩
  · change 257 ≤ (List.replicate 257 false).length
    rw [List.length_replicate]
  · intro s hs
    cases hs

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode yesInstance).length ∧
        R (bitEncode yesInstance, w) = true) ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode orderInstance).length →
        R (bitEncode orderInstance, w) = false := by
  obtain ⟨p, R, hR, hL⟩ := longestCommonSubsequence_mem_NP
  obtain ⟨w, hw, hv⟩ := (hL (bitEncode yesInstance)).mp yesAccepted
  refine ⟨p, R, hR, ⟨w, hw, hv⟩, ?_⟩
  intro u hu
  rw [Bool.eq_false_iff]
  intro hv
  have hy := (hL (bitEncode orderInstance)).mpr ⟨u, hu, hv⟩
  simp only [orderRejected, Bool.false_eq_true] at hy

end CSLibExtTest.Complexity.NPComplete.LongestCommonSubsequenceLongestCommonSubsequenceMemNP
