/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KCapacitatedTreePartitionMemNP

/-!
# Tests for k-CAPACITATED TREE PARTITION membership

The verifier must allow isolated vertices when `k = 1` even for unbounded binary vertex counts,
and reject duplicate edges even when the empty forest would meet the cost and capacity bounds.
-/

namespace CSLibExtTest.Complexity.NPComplete.KCapacitatedTreePartitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.KCapacitatedTreePartition
open MetaMathlibExt.Complexity.NPComplete.BoundedDiameterSpanningTree
  (BoundedDiameterSpanningTreeInstance endpoints)

private def isolated (n : ℕ) := bitEncode ((n, [], 1, 1) : BoundedDiameterSpanningTreeInstance)

private def duplicate :=
  bitEncode ((2, [(0, 1, 0), (0, 1, 1)], 1, 1) : BoundedDiameterSpanningTreeInstance)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ n, ∃ w : List Bool, w.length ≤ p.eval (isolated n).length ∧ R (isolated n, w) = true) ∧
    ¬∃ w : List Bool, w.length ≤ p.eval duplicate.length ∧ R (duplicate, w) = true := by
  obtain ⟨p, R, hR, h⟩ := kCapacitatedTreePartition_mem_NP
  refine ⟨p, R, hR, fun n => (h _).mp ?_, mt (h _).mpr ?_⟩
  · simp only [isolated, kCapacitatedTreePartitionDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨by simp [WellFormed, endpoints], [], List.Sublist.refl _, ?_, fun v => ?_, by simp⟩
    · have he : forest (n, [], 1, 1) [] = ⊥ := by
        ext u v
        simp [forest, Cslib.Complexity.Karp.edgeGraph]
      rw [he]
      exact SimpleGraph.isAcyclic_bot
    · rw [Nat.card_coe_set_eq]
      exact (Set.ncard_pos (Set.toFinite _)).2
        ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 rfl⟩
  · simp [duplicate, kCapacitatedTreePartitionDec, bitDecode_bitEncode, WellFormed, endpoints]

-- With no vertices, the size condition is vacuous even at a large capacity.
example : kCapacitatedTreePartitionDec
    (bitEncode ((0, [], 100, 1) : BoundedDiameterSpanningTreeInstance)) = true := by
  simp only [kCapacitatedTreePartitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, endpoints], [], List.Sublist.refl _, ?_, fun v => Fin.elim0 v,
    by simp⟩
  intro v
  exact Fin.elim0 v

end CSLibExtTest.Complexity.NPComplete.KCapacitatedTreePartitionMemNP
