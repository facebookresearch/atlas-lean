/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThresholdEditingMemNP
import CSLibExt.Complexity.NPComplete.ThresholdGraphEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Threshold editing verifier tests

A four-vertex path needs an edit. Adding one edge turns it into a triangle with a leaf.
The same polynomially bounded verifier must distinguish the two budgets.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThresholdEditingMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open ThresholdEditing
open Cslib.Complexity.Karp (edgeGraph)
open SimpleGraph

private def path (k : ℕ) : ThresholdEditingInstance := (4, [(0, 1), (2, 1), (2, 3)], k)

private theorem one_edit : thresholdEditingDec (bitEncode (path 1)) = true := by
  simp only [thresholdEditingDec, bitDecode_bitEncode, decide_eq_true_eq]
  let H := edgeGraph 4 [(0, 1), (2, 1), (2, 3), (3, 1)]
  refine ⟨by unfold WellFormed path; decide, H, (ThresholdNumber.isThresholdGraph_iff H).mpr ?_, ?_⟩
  · refine ⟨fun v => if v = 0 then 0 else if v = 1 then 2 else 1, 1, ?_⟩
    intro a b h
    fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim | norm_num [H, edgeGraph]
  · have sub : symmDiff (edgeGraph 4 [(0, 1), (2, 1), (2, 3)]).edgeSet H.edgeSet ⊆
        ({s(1, 3)} : Set (Sym2 (Fin 4))) := by
      intro e
      induction e using Sym2.ind with
      | mk a b =>
        rw [Set.mem_symmDiff, mem_edgeSet, mem_edgeSet, Set.mem_singleton_iff, Sym2.eq_iff]
        fin_cases a <;> fin_cases b <;> simp [H, edgeGraph]
    exact (Set.ncard_le_ncard sub).trans (Set.ncard_singleton _).le

private theorem no_edits : thresholdEditingDec (bitEncode (path 0)) = false := by
  simp only [thresholdEditingDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, H, ht, hcost⟩
  have eq := symmDiff_eq_bot.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hcost))
  obtain rfl := SimpleGraph.edgeSet_injective eq
  change ThresholdNumber.IsThresholdGraph (edgeGraph 4 [(0, 1), (2, 1), (2, 3)]) at ht
  obtain ⟨w, t, hw⟩ := (ThresholdNumber.isThresholdGraph_iff _).mp ht
  have h₁ := (hw 0 1 (by decide)).mp (by simp [edgeGraph])
  have h₂ := (hw 2 3 (by decide)).mp (by simp [edgeGraph])
  have h₃ := not_lt.mp (mt (hw 0 2 (by decide)).mpr (by simp [edgeGraph]))
  have h₄ := not_lt.mp (mt (hw 1 3 (by decide)).mpr (by simp [edgeGraph]))
  linarith

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ k : ℕ, k ≤ 1 →
      ((∃ w : List Bool, w.length ≤ p.eval (bitEncode (path k)).length ∧
        R (bitEncode (path k), w) = true) ↔ k = 1) := by
  obtain ⟨p, R, hr, h⟩ := thresholdEditing_mem_NP
  refine ⟨p, R, hr, fun k hk => ?_⟩
  rw [← h]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> simp [one_edit, no_edits]

example : thresholdEditingDec (bitEncode ((3, [(0, 1), (1, 0)], 5) : ThresholdEditingInstance)) =
    false := by
  simp [thresholdEditingDec, WellFormed]

end CSLibExtTest.Complexity.NPComplete.ThresholdEditingMemNP
