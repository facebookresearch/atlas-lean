/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CapacitatedSpanningTreeMemNP

/-!
# Certificates for CAPACITATED SPANNING TREE

A single vertex needs no edges even when its root demand is positive. The same verifier
must reject a reverse duplicate in the input graph and a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete.CapacitatedSpanningTreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTree

private def singleton : CapacitatedSpanningTreeInstance := (1, [], 0, [37], 0)

private def duplicate : CapacitatedSpanningTreeInstance :=
  (2, [(1, 0, 1, 1), (0, 1, 2, 0)], 1, [1, 0], 1)

private theorem accepted : capacitatedSpanningTreeDec (bitEncode singleton) = true := by
  classical
  simp only [capacitatedSpanningTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, endpoints, singleton], by decide, ⊥, bot_le, ?_, ?_, by simp⟩
  · change (⊥ : SimpleGraph (Fin 1)).IsTree
    rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
    simp
  · apply le_of_eq
    apply Finset.sum_eq_zero
    intro e he
    simp [SimpleGraph.mem_edgeFinset] at he

private theorem rejected : capacitatedSpanningTreeDec (bitEncode duplicate) = false := by
  classical
  simp only [capacitatedSpanningTreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  revert hw
  unfold WellFormed endpoints duplicate
  decide

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w, w.length ≤ p.eval (bitEncode singleton).length ∧ v (bitEncode singleton, w) = true) ∧
    (∀ x ∈ [bitEncode duplicate, [true]], ∀ w : List Bool, w.length ≤ p.eval x.length →
      v (x, w) = false) := by
  obtain ⟨p, v, hp, h⟩ := capacitatedSpanningTree_mem_NP
  refine ⟨p, v, hp, (h _).1 accepted, fun x hx w hw => ?_⟩
  have hn : capacitatedSpanningTreeDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact rejected
    · rfl
  exact Bool.eq_false_iff.2 fun hv => Bool.false_ne_true (hn.symm.trans ((h _).2 ⟨w, hw, hv⟩))

end CSLibExtTest.Complexity.NPComplete.CapacitatedSpanningTreeMemNP
