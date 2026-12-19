/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SideChainPositioningSideChainPositioningMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Tests for side-chain positioning in NP -/

namespace MetaMathlibExt.Complexity.NPComplete.SideChainPositioning

open BitstringEncoding

private def matrix : List (List (ℕ × ℕ)) :=
  [[(0, 0), (8, 0)], [(0, 4), (0, 0)]]

private def instanceWithBound (k : ℕ × ℕ) : SideChainPositioningInstance :=
  (2, [0, 1], [(1, 0), (0, 2)], matrix, k)

private theorem wellFormed (k : ℕ × ℕ) : WellFormed (instanceWithBound k) := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · simp [instanceWithBound]
  · intro j hj
    change j < 2 at hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> simp [instanceWithBound]
  · simp [instanceWithBound, matrix]

private theorem energy (k : ℕ × ℕ) :
    totalEnergy (instanceWithBound k) (fun a => a.val) = -5 := by
  change ∑ a : Fin 2, selfEnergy (instanceWithBound k) a.val +
      ∑ a : Fin 2, ∑ b ∈ Finset.Iio a, pairEnergy (instanceWithBound k) a.val b.val = -5
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have h₀ : Finset.Iio (0 : Fin 2) = ∅ := by decide
  have h₁ : Finset.Iio (1 : Fin 2) = {0} := by decide
  rw [h₀, h₁, Finset.sum_empty, Finset.sum_singleton]
  rfl

private theorem accepts : sideChainPositioningDec (bitEncode (instanceWithBound (0, 5))) := by
  classical
  rw [sideChainPositioningDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨wellFormed _, fun a => a.val, ?_, ?_⟩
  · intro a
    fin_cases a <;> decide
  · rw [energy]
    decide

private theorem rejectsEnergy :
    sideChainPositioningDec (bitEncode (instanceWithBound (0, 6))) = false := by
  classical
  rw [sideChainPositioningDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, c, hc, he⟩
  have h : c = fun a => a.val := by
    funext a
    obtain ⟨hlt, heq⟩ := hc a
    change c a < 2 at hlt
    have : c a = 0 ∨ c a = 1 := by omega
    rcases this with h | h <;> simp [instanceWithBound, h] at heq ⊢ <;> omega
  rw [h, energy] at he
  exact (by decide : ¬ (-5 : ℤ) ≤ intOf (0, 6)) he

private def malformed : SideChainPositioningInstance :=
  (3, [0, 1], [(1, 0), (0, 2)], matrix, (0, 5))

private theorem rejectsMalformed : sideChainPositioningDec (bitEncode malformed) = false := by
  classical
  rw [sideChainPositioningDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  intro h
  exact (by decide : 2 ∉ ([0, 1] : List ℕ)) (h.1.2.1 2 (by decide))

private theorem rejectsTruncated : sideChainPositioningDec [true] = false := rfl

example :
    ∃ p : Polynomial ℕ, ∃ R : (List Bool × List Bool) → Bool,
      ComplexityTheory.IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval (bitEncode (instanceWithBound (0, 5))).length ∧
        R (bitEncode (instanceWithBound (0, 5)), w)) ∧
      (∀ x ∈ [bitEncode (instanceWithBound (0, 6)), bitEncode malformed, [true]],
        ∀ w, w.length ≤ p.eval x.length → R (x, w) = false) := by
  obtain ⟨p, R, hp, hR⟩ := sideChainPositioning_mem_NP
  refine ⟨p, R, hp, (hR _).mp accepts, ?_⟩
  intro x hx w hw
  have hdec : sideChainPositioningDec x = false := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact rejectsEnergy
    · exact rejectsMalformed
    · exact rejectsTruncated
  apply Bool.eq_false_iff.mpr
  intro h
  have := (hR _).mpr ⟨w, hw, h⟩
  simp [hdec] at this

end MetaMathlibExt.Complexity.NPComplete.SideChainPositioning
