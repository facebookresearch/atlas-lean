/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnboundedKnapsackHardness
import CSLibExt.Complexity.NPComplete.UnboundedKnapsackMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete

/-! Boundary cases for the SUBSET SUM reduction and its use with the NP verifier. -/

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedKnapsack

open BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp

example : NPComplete unboundedKnapsackDec :=
  NPComplete.mk unboundedKnapsack_mem_NP
    (NPHard.of_polyManyOneRed subsetSumDec_npHard subsetSumDec_polyManyOneRed_unboundedKnapsack)

-- The empty source list has no markers, so it accepts precisely target zero.
example (t : ℕ) : unboundedKnapsackDec (transform (encodeSS [] t)) = true ↔ t = 0 := by
  rw [← transform_correct, subsetSumDec_encodeSS_eq_true]
  simp [eq_comm]

-- Two equal entries have different markers. The zero can be skipped.
example : transform (encodeSS [0, 3, 3] 6) = bitEncode
    (([(57, 57), (82, 82), (84, 84), (57, 57), (58, 58), (60, 60)], 223, 223) :
      UnboundedKnapsackInstance) := transform_encode [0, 3, 3] 6

example : unboundedKnapsackDec (transform (encodeSS [0, 3, 3] 6)) = true := by
  simp only [transform_encode, unboundedKnapsackDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨[0, 1, 1, 1, 0, 0], rfl, by decide, by decide⟩

-- Even with unlimited multiplicities a single occurrence cannot be taken twice.
example : unboundedKnapsackDec (transform (encodeSS [2] 4)) = false := by
  rw [← transform_correct, Bool.eq_false_iff, ne_eq, subsetSumDec_encodeSS_eq_true]
  rintro ⟨l, hl, hs⟩
  have := hl.sum_le_sum (fun _ _ => Nat.zero_le _)
  simp [hs] at this

-- The total reduction rejects a truncated frame and a noncanonical entry after
-- a zero target. Ignoring the malformed framing or normalizing the entry could
-- turn these into yes-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ x, subsetSumDec x = unboundedKnapsackDec (f x)) ∧
    unboundedKnapsackDec (f [true]) = false ∧
    unboundedKnapsackDec (f [false, true, false, false]) = false := by
  obtain ⟨f, hf, h⟩ := subsetSumDec_polyManyOneRed_unboundedKnapsack
  have bad (x : List Bool) (hx : SSVerify.decodeSS x = none) :
      unboundedKnapsackDec (f x) = false := by
    classical
    rw [← h, Bool.eq_false_iff, ne_eq, subsetSumDec, decide_eq_true_eq]
    rintro ⟨as, t, he, _⟩
    rw [SSVerify.decodeSS_eq_some.mpr he] at hx
    contradiction
  exact ⟨f, hf, h, bad _ rfl, bad _ rfl⟩

end MetaMathlibExt.Complexity.NPComplete.UnboundedKnapsack
