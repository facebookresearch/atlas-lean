/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaximumNashSocialWelfareHardness
import CSLibExt.Complexity.NPComplete.MaximumNashSocialWelfareMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the two-agent reduction and its composition with SAT -/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumNashSocialWelfare

open BitstringEncoding Partition

-- The two occurrences of the same positive weight can go to different agents.
example : MaximumNashSocialWelfareFeasible (3, [[4, 0, 4], [4, 0, 4]], 16) := by
  have h := twoAgents_iff (xs := [4, 0, 4]) (b := 4) rfl
  exact (h.mpr ⟨[4], by decide, rfl⟩).2

-- Weights [1, 2] give target 3 after doubling, not a rounded half of 3.
example : maximumNashSocialWelfareDec (bitEncode (twoAgents 3 [2, 4])) = false := by
  have h := twoAgents_iff (xs := [2, 4]) (b := 3) rfl
  rw [Bool.eq_false_iff, ne_eq]
  simp only [maximumNashSocialWelfareDec, bitDecode_bitEncode, decide_eq_true_eq, h]
  intro hs
  obtain ⟨s, -, he⟩ := (feasible_iff_doubled_sublist [1, 2]).mpr hs
  change s.sum * 2 = 3 at he
  omega

-- As in `Karp.PartitionTests`, the noncanonical payload [false] represents 2.
-- Neither that singleton nor a truncated frame is the feasible empty list.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    maximumNashSocialWelfareDec (f []) = true ∧
    maximumNashSocialWelfareDec (f [true, false, false]) = false ∧
    maximumNashSocialWelfareDec (f [true, false]) = false := by
  obtain ⟨f, hf, preserve⟩ := partition_reduction
  refine ⟨f, hf, ?_⟩
  have empty : bitDecode (α := List ℕ) [] = some [] := rfl
  have single : bitDecode (α := List ℕ) [true, false, false] = some [2] := by decide
  have truncated : bitDecode (α := List ℕ) [true, false] = none := rfl
  simp only [← preserve, partitionDec, empty, single, truncated, decide_eq_true_eq,
    decide_eq_false_iff_not, and_true]
  refine ⟨⟨[], .slnil, rfl⟩, ?_⟩
  rintro ⟨s, hs, he⟩
  rcases List.sublist_cons_iff.mp hs with h | ⟨t, rfl, h⟩
  · simp [List.sublist_nil.mp h] at he
  · simp [List.sublist_nil.mp h] at he

example : Cslib.Complexity.NPComplete maximumNashSocialWelfareDec :=
  Cslib.Complexity.NPComplete.mk maximumNashSocialWelfare_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_maximumNashSocialWelfare)

end MetaMathlibExt.Complexity.NPComplete.MaximumNashSocialWelfare
