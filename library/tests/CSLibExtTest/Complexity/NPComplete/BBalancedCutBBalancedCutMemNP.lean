/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BBalancedCutBBalancedCutMemNP

/-!
# Tests for B-BALANCED CUT membership in NP
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BBalancedCut

private def instanceWithBound (k : ℕ) : BBalancedCutInstance :=
  (2, [3, 3], [(0, 1, 5)], (1, 2), k)

private def repeatedEdge : BBalancedCutInstance :=
  (2, [3, 3], [(0, 1, 5), (1, 0, 1)], (1, 2), 6)

private theorem malformedInstance :
    bBalancedCutDec (bitEncode repeatedEdge) = false := by
  simp only [bBalancedCutDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hW, _⟩
  have he := hW.2.2.2.1 (0, 1, 5) (by simp [repeatedEdge]) (1, 0, 1)
    (by simp [repeatedEdge]) (Or.inr ⟨rfl, rfl⟩)
  exact (by decide : ((0, 1, 5) : ℕ × ℕ × ℕ) ≠ (1, 0, 1)) he

private def atBudget : BBalancedCutInstance :=
  (3, [1, 2, 6], [(0, 1, 11), (1, 2, 7)], (1, 3), 7)

private theorem yesInstance : bBalancedCutDec (bitEncode atBudget) = true := by
  simp only [bBalancedCutDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, {0, 1}, ?_, ?_, ?_⟩
  · simp [WellFormed, atBudget]
  · simp [atBudget]
  · decide
  · decide

private theorem overBudget : bBalancedCutDec (bitEncode (instanceWithBound 4)) = false := by
  simp only [bBalancedCutDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, C, hC, hb, hc⟩
  have hs : C ⊆ Finset.range 2 := fun v hv => Finset.mem_range.mpr (hC v hv)
  have vertex (v : ℕ) (hv : v < 2) : v = 0 ∨ v = 1 := by omega
  by_cases h₀ : 0 ∈ C <;> by_cases h₁ : 1 ∈ C
  · have h : C = Finset.range 2 := by
      apply Finset.Subset.antisymm hs
      intro v hv
      rcases vertex v (Finset.mem_range.mp hv) with rfl | rfl
      · exact h₀
      · exact h₁
    subst C
    exact (by decide : ¬ 1 * weight (instanceWithBound 4) (Finset.range 2) ≤
      2 * min (weight (instanceWithBound 4) (Finset.range 2)) (weight (instanceWithBound 4) ∅))
      (by simpa [instanceWithBound] using hb)
  · simp [cutCost, instanceWithBound, h₀, h₁] at hc
  · simp [cutCost, instanceWithBound, h₀, h₁] at hc
  · have h : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      rcases vertex v (Finset.mem_range.mp (hs hv)) with rfl | rfl
      · exact h₀ hv
      · exact h₁ hv
    subst C
    exact (by decide : ¬ 1 * weight (instanceWithBound 4) (Finset.range 2) ≤
      2 * min (weight (instanceWithBound 4) ∅) (weight (instanceWithBound 4) (Finset.range 2)))
      (by simpa [instanceWithBound] using hb)

example :
    ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
      Cslib.Complexity.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode atBudget).length ∧
        R (bitEncode atBudget, w) = true) ∧
      (∀ w : List Bool, w.length ≤ p.eval (bitEncode (instanceWithBound 4)).length →
        R (bitEncode (instanceWithBound 4), w) = false) ∧
      (∀ w : List Bool, w.length ≤ p.eval (bitEncode repeatedEdge).length →
        R (bitEncode repeatedEdge, w) = false) ∧
      (∀ w : List Bool, w.length ≤ p.eval 0 → R ([], w) = false) := by
  obtain ⟨p, R, hp, hR⟩ := bBalancedCut_mem_NP
  refine ⟨p, R, hp, (hR _).mp yesInstance, ?_, ?_, ?_⟩
  · intro w hw
    cases h : R (bitEncode (instanceWithBound 4), w)
    · rfl
    · exact Bool.noConfusion (overBudget.symm.trans ((hR _).mpr ⟨w, hw, h⟩))
  · intro w hw
    cases h : R (bitEncode repeatedEdge, w)
    · rfl
    · exact Bool.noConfusion (malformedInstance.symm.trans ((hR _).mpr ⟨w, hw, h⟩))
  · intro w hw
    cases h : R ([], w)
    · rfl
    · have hnone : bBalancedCutDec [] = false := rfl
      exact Bool.noConfusion (hnone.symm.trans ((hR _).mpr ⟨w, hw, h⟩))
