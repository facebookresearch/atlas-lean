/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CapacitatedLotSizingSetupTimesMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Fractional production and zero processing time in capacitated lot sizing -/

namespace CSLibExtTest.Complexity.NPComplete.CapacitatedLotSizingSetupTimesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CapacitatedLotSizingSetupTimes

private def splitLots := bitEncode
  ((2, [(2, 1, [0, 1])], [2, 2]) : CapacitatedLotSizingSetupTimesInstance)

private def setupOnlyLots (d c : ℕ) := bitEncode
  ((1, [(0, 1, [d])], [c]) : CapacitatedLotSizingSetupTimesInstance)

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval splitLots.length ∧ V (splitLots, w)) ∧
    (∀ n, ∃ w : List Bool, w.length ≤ p.eval (setupOnlyLots n 1).length ∧
      V (setupOnlyLots n 1, w)) ∧
    ∀ x ∈ [setupOnlyLots 1 0, []], ¬∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) := by
  classical
  obtain ⟨p, V, hp, h⟩ := capacitatedLotSizingSetupTimes_mem_NP
  refine ⟨p, V, hp, (h _).mp ?_, fun n => (h _).mp ?_, fun x hx => ?_⟩
  · simp only [splitLots, capacitatedLotSizingSetupTimesDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨by simp [WellFormed], fun _ _ => 1 / 2, fun _ _ => true, by intros; norm_num,
      by simp, ?_, ?_⟩
    · intro j t
      fin_cases j
      change ∑ u ∈ Finset.univ.filter (· ≤ (t : Fin 2)),
        (([0, 1].getD u.val 0 : ℕ) : ℝ) ≤ ∑ _u ∈ Finset.univ.filter (· ≤ (t : Fin 2)), (1 : ℝ) / 2
      simp only [Finset.sum_filter, Fin.sum_univ_two]
      fin_cases t <;> norm_num [List.getD, Fin.le_def]
    · intro t
      fin_cases t <;> norm_num [Fin.sum_univ_one, List.getD]
  · simp only [setupOnlyLots, capacitatedLotSizingSetupTimesDec, bitDecode_bitEncode,
      decide_eq_true_eq]
    refine ⟨by simp [WellFormed], fun _ _ => n, fun _ _ => true, by simp, by simp, ?_, ?_⟩
    · intro j t
      fin_cases j
      fin_cases t
      simp [List.getD]
    · intro t
      fin_cases t
      simp [List.getD]
  · rw [← h]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp only [setupOnlyLots, capacitatedLotSizingSetupTimesDec, bitDecode_bitEncode,
        decide_eq_true_eq]
      rintro ⟨-, a, y, -, hy, hd, hc⟩
      have h₁ := hd 0 0
      have h₂ := hc 0
      norm_num [Finset.sum_filter, Fin.sum_univ_one, List.getD] at h₁ h₂
      simp [hy 0 0 (lt_of_lt_of_le zero_lt_one h₁)] at h₂
    · exact Bool.false_ne_true

#print axioms capacitatedLotSizingSetupTimes_mem_NP

end CSLibExtTest.Complexity.NPComplete.CapacitatedLotSizingSetupTimesMemNP
