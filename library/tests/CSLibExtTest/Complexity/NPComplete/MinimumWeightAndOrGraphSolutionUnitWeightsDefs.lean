/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeightsDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeights

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolution
  (MinimumWeightAndOrGraphSolutionInstance)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumWeightAndOrGraphSolutionInstance) :
    minimumWeightAndOrGraphSolutionUnitWeightsDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumWeightAndOrGraphSolution.MinimumWeightAndOrGraphSolutionFeasible i := by
  simp [minimumWeightAndOrGraphSolutionUnitWeightsDec, bitDecode_bitEncode]

/-- A lone or-vertex `s` with no arcs is a solution of weight `0`. -/
example :
    minimumWeightAndOrGraphSolutionUnitWeightsDec
        (bitEncode ((1, 0, [], [false], 1) : MinimumWeightAndOrGraphSolutionInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨⟨⟨by decide, by simp, by simp, ⟨id, by simp⟩, by decide, rfl,
    by decide⟩, by simp⟩, {0}, ∅, by simp, by simp, by simp, ?_, ?_, by simp⟩
  · intro v hv hf
    simp at hv
    simp [hv] at hf
  · intro v _ _ ⟨a, ha, _⟩
    simp at ha

/-- An and-vertex `s` with two unit arcs needs weight `2`, above the bound `1`. -/
example :
    WellFormed ((3, 0, [(0, 1, 1), (0, 2, 1)], [true, false, false], 1) :
        MinimumWeightAndOrGraphSolutionInstance) ∧
      minimumWeightAndOrGraphSolutionUnitWeightsDec (bitEncode
        ((3, 0, [(0, 1, 1), (0, 2, 1)], [true, false, false], 1) :
          MinimumWeightAndOrGraphSolutionInstance)) = false := by
  have hw : WellFormed ((3, 0, [(0, 1, 1), (0, 2, 1)], [true, false, false], 1) :
      MinimumWeightAndOrGraphSolutionInstance) :=
    ⟨⟨by decide, by decide, by decide, ⟨id, by simp⟩, by decide, rfl, by decide⟩, by decide⟩
  have hf : ¬ MinimumWeightAndOrGraphSolution.MinimumWeightAndOrGraphSolutionFeasible
      ((3, 0, [(0, 1, 1), (0, 2, 1)], [true, false, false], 1) :
        MinimumWeightAndOrGraphSolutionInstance) := by
    rintro ⟨V', A', hs, -, -, hand, -, hK⟩
    have h0 : 0 ∈ A' := hand 0 hs rfl 0 (by decide) rfl
    have h1 : 1 ∈ A' := hand 0 hs rfl 1 (by decide) rfl
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k =>
      (([(0, 1, 1), (0, 2, 1)] : List (ℕ × ℕ × ℕ)).getD k (0, 0, 0)).2.2)
      (Finset.insert_subset_iff.2 ⟨h0, Finset.singleton_subset_iff.2 h1⟩)
      (fun _ _ _ => Nat.zero_le _)
    simp at this hK
    omega
  exact ⟨hw, by simp [minimumWeightAndOrGraphSolutionUnitWeightsDec, bitDecode_bitEncode, hw, hf]⟩

/-- An arc of weight `2` is malformed here, although the general problem accepts the
instance: the or-vertex `s` uses its one arc, of weight `2 ≤ 2`. -/
example :
    MinimumWeightAndOrGraphSolution.WellFormed
        ((2, 0, [(0, 1, 2)], [false, false], 2) : MinimumWeightAndOrGraphSolutionInstance) ∧
      MinimumWeightAndOrGraphSolution.MinimumWeightAndOrGraphSolutionFeasible
        ((2, 0, [(0, 1, 2)], [false, false], 2) : MinimumWeightAndOrGraphSolutionInstance) ∧
      minimumWeightAndOrGraphSolutionUnitWeightsDec (bitEncode
        ((2, 0, [(0, 1, 2)], [false, false], 2) : MinimumWeightAndOrGraphSolutionInstance)) =
          false := by
  have hw : ¬ WellFormed
      ((2, 0, [(0, 1, 2)], [false, false], 2) : MinimumWeightAndOrGraphSolutionInstance) :=
    fun h => absurd (h.2 _ (List.mem_singleton_self _)) (by decide)
  refine ⟨⟨by decide, by decide, by decide, ⟨id, by simp⟩, by decide, rfl, by decide⟩,
    ⟨{0, 1}, {0}, by simp, by simp, by simp, ?_, ?_, by simp⟩,
    by simp [minimumWeightAndOrGraphSolutionUnitWeightsDec, bitDecode_bitEncode, hw]⟩
  · intro v hv hf
    simp at hv
    rcases hv with rfl | rfl <;> simp at hf
  · intro v hv _ _
    simp at hv
    rcases hv with rfl | rfl
    · exact ⟨0, by simp, by decide, rfl⟩
    · simp_all

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumWeightAndOrGraphSolutionUnitWeightsDec [true] = false := by
  have h : bitDecode (α := MinimumWeightAndOrGraphSolutionInstance) [true] = none := rfl
  simp [minimumWeightAndOrGraphSolutionUnitWeightsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionUnitWeights
