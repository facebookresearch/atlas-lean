/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedDMemNP
import Mathlib.Tactic.FinCases

/-!
# Fixed degree bound: a cycle at the threshold and a reversed duplicate
-/

namespace CSLibExtTest.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedDMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedD
open MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraph
  (DegreeBoundedConnectedSubgraphInstance)
open Cslib.Complexity.Karp (edgeGraph)

private abbrev cycleEdges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 0)]

-- All three edges are needed, so the verifier must allow more than a spanning tree.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∀ x, degreeBoundedConnectedSubgraphFixedDDec 2 x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true) ∧
    ∃ w : List Bool,
      let x := bitEncode ((3, cycleEdges, 2, 3) : DegreeBoundedConnectedSubgraphInstance)
      w.length ≤ p.eval x.length ∧ V (x, w) = true := by
  classical
  obtain ⟨p, V, hV, h⟩ := degreeBoundedConnectedSubgraphFixedD_mem_NP 2 le_rfl
  refine ⟨p, V, hV, h, (h _).mp ?_⟩
  simp only [degreeBoundedConnectedSubgraphFixedDDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨by decide, by decide, by decide, by decide⟩, rfl⟩,
    cycleEdges, List.Sublist.refl _, le_rfl, ?_, ?_⟩
  · have heq : edgeGraph 3 cycleEdges = ⊤ := by
      ext u v
      fin_cases u <;> fin_cases v <;> simp [edgeGraph, cycleEdges]
    change (edgeGraph 3 cycleEdges).Connected
    rw [heq]
    exact SimpleGraph.connected_top
  · intro v
    have hlt := SimpleGraph.degree_lt_card_verts (G := edgeGraph 3 cycleEdges) v
    rw [Fintype.card_fin] at hlt
    exact Nat.le_of_lt_succ hlt

-- A reversed copy of a selected edge invalidates even an otherwise feasible instance.
example : degreeBoundedConnectedSubgraphFixedDDec 2
    (bitEncode ((3, (1, 0) :: cycleEdges, 2, 3) : DegreeBoundedConnectedSubgraphInstance)) =
      false := by
  simp only [degreeBoundedConnectedSubgraphFixedDDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => (h.1.1.1.2 (1, 0) List.mem_cons_self).2.2.2 (by decide)

end CSLibExtTest.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedDMemNP
