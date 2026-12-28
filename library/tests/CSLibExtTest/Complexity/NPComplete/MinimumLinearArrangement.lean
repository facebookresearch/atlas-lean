/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumLinearArrangement
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# MINIMUM LINEAR ARRANGEMENT tests
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumLinearArrangement

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumLinearArrangement

-- The center of the path occupies the middle position.
example : minimumLinearArrangementDec
    (bitEncode ((3, [(0, 1), (0, 2)], 2) : MinimumLinearArrangementInstance)) = true := by
  classical
  simp only [minimumLinearArrangementDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, [1, 0, 2], by decide, by decide⟩
  simp [WellFormed]

-- Every edge of the two-edge path contributes at least one.
example : minimumLinearArrangementDec
    (bitEncode ((3, [(0, 1), (0, 2)], 1) : MinimumLinearArrangementInstance)) = false := by
  classical
  simp only [minimumLinearArrangementDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, l, hl, hcost⟩
  have hzero : 0 ∈ l := hl.mem_iff.mpr (by simp)
  have h₁ : l.idxOf 0 ≠ l.idxOf 1 := by
    intro h
    have := (List.idxOf_inj hzero).mp h
    omega
  have h₂ : l.idxOf 0 ≠ l.idxOf 2 := by
    intro h
    have := (List.idxOf_inj hzero).mp h
    omega
  change Nat.dist (l.idxOf 0) (l.idxOf 1) + Nat.dist (l.idxOf 0) (l.idxOf 2) ≤ 1 at hcost
  unfold Nat.dist at hcost
  omega

-- The two orientations of the same edge invalidate the encoding.
example : minimumLinearArrangementDec
    (bitEncode ((3, [(0, 1), (1, 0)], 5) : MinimumLinearArrangementInstance)) = false := by
  simp [minimumLinearArrangementDec, WellFormed]

-- The opening frame has no payload.
example : minimumLinearArrangementDec [true] = false := by
  have h : bitDecode (α := MinimumLinearArrangementInstance) [true] = none := by decide
  simp [minimumLinearArrangementDec, h]

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- A single polynomial-time map handles both satisfiability outcomes and the decoder failure.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    minimumLinearArrangementDec (f (encodeCNF [[(0, true), (1, false)], [(0, false)]])) = true ∧
    minimumLinearArrangementDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    minimumLinearArrangementDec (f [true]) = false := by
  obtain ⟨f, hf, hc⟩ := satDec_polyManyOneRed_minimumLinearArrangement
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hc, satDec_encodeCNF]
    refine ⟨fun _ => false, fun C hC => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨1, false, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
  · rw [← hc]
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
    have ht := hv [(0, true)] (by simp)
    have hf' := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at ht hf'
    obtain ⟨a, b, ⟨rfl, rfl⟩, ha⟩ := ht
    obtain ⟨a, b, ⟨rfl, rfl⟩, hb⟩ := hf'
    simp [ha] at hb
  · rw [← hc]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.MinimumLinearArrangement
