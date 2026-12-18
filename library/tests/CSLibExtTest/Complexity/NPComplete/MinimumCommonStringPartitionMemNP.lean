/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumCommonStringPartitionMemNP

/-!
# MINIMUM COMMON STRING PARTITION NP membership tests

The tests decide the strings `1 2` and `2 1` with the bounds two and one, a pair of strings that
are not permutations of each other and an undecodable bit string, and they extract the verifier
that NP membership provides: it accepts a short certificate for the bound two and rejects every
short certificate for the bound one.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumCommonStringPartitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumCommonStringPartition

-- `A = 1 2` and `B = 2 1`, with the bound `K`.
private def swap (K : ℕ) : MinimumCommonStringPartitionInstance := ([1, 2], [2, 1], K)

-- The blocks `1` and `2` partition both strings.
private theorem swap_two_accepted :
    minimumCommonStringPartitionDec (bitEncode (swap 2)) = true := by
  simp only [minimumCommonStringPartitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨List.Perm.swap _ _ _, [[1], [2]], [[2], [1]], rfl, rfl, List.Perm.swap _ _ _, le_rfl⟩

-- A single block would be all of `A`, which is not `B`.
private theorem swap_one_rejected :
    minimumCommonStringPartitionDec (bitEncode (swap 1)) = false := by
  simp only [minimumCommonStringPartitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, P, Q, hP, hQ, hperm, hlen⟩
  rcases P with _ | ⟨p, _ | ⟨p', P⟩⟩
  · simp [swap] at hP
  · rw [List.perm_singleton.mp hperm] at hQ
    simp only [swap, List.flatten_cons, List.flatten_nil, List.append_nil] at hP hQ
    rw [hP] at hQ
    simp at hQ
  · simp [swap] at hlen

-- `1` and `2` are not permutations of each other.
example : minimumCommonStringPartitionDec
    (bitEncode (([1], [2], 1) : MinimumCommonStringPartitionInstance)) = false := by
  simp only [minimumCommonStringPartitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨h, -⟩
  exact absurd h (by unfold WellFormed; decide)

example : minimumCommonStringPartitionDec [true] = false := by
  have hd : bitDecode (α := MinimumCommonStringPartitionInstance) [true] = none := rfl
  simp [minimumCommonStringPartitionDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (swap 2)).length ∧
      R (bitEncode (swap 2), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (swap 1)).length →
      R (bitEncode (swap 1), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := minimumCommonStringPartition_mem_NP
  refine ⟨p, R, hR, (h _).mp swap_two_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (swap 1), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [swap_one_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MinimumCommonStringPartitionMemNP
