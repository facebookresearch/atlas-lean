/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumSubforestMemNP

/-!
# Tests for the MAXIMUM SUBFOREST verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumSubforestMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.MaximumSubforest
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPi (SimpleEdgeList)

private abbrev longer : MaximumSubforestInstance := (2, [(0, 1)], [(3, [(0, 1), (1, 2)])], 1)
private abbrev singleton : MaximumSubforestInstance := (2, [(0, 1)], [(1, [])], 1)

-- A single edge avoids a longer path, but even deleting every edge leaves a singleton copy.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode longer).length ∧
      V (bitEncode longer, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode singleton).length →
      V (bitEncode singleton, w) = false) := by
  obtain ⟨p, V, hV, spec⟩ := maximumSubforest_mem_NP
  refine ⟨p, V, hV, (spec _).mp ?_, fun w hw => ?_⟩
  · have edge : edgeGraph 2 [(0, 1)] = SimpleGraph.pathGraph 2 := by
      ext u v
      fin_cases u <;> fin_cases v <;> simp [edgeGraph, SimpleGraph.pathGraph_adj]
    have path : edgeGraph 3 [(0, 1), (1, 2)] = SimpleGraph.pathGraph 3 := by
      ext u v
      fin_cases u <;> fin_cases v <;> simp [edgeGraph, SimpleGraph.pathGraph_adj]
    simp only [maximumSubforestDec, bitDecode_bitEncode, decide_eq_true_eq]
    simp only [WellFormed, MaximumSubforestFeasible, longer, List.mem_singleton, forall_eq,
      edge, path]
    refine ⟨⟨by unfold SimpleEdgeList; decide, SimpleGraph.isTree_pathGraph_add_one 1,
      ⟨by unfold SimpleEdgeList; decide, SimpleGraph.isTree_pathGraph_add_one 2⟩, by decide⟩,
      [(0, 1)], .refl _, le_rfl, ?_⟩
    rintro ⟨f⟩
    have := Fintype.card_le_of_injective f.toHom f.injective
    simp at this
  · rw [Bool.eq_false_iff]
    intro ha
    have h := (spec _).mpr ⟨w, hw, ha⟩
    simp only [maximumSubforestDec, bitDecode_bitEncode, decide_eq_true_eq] at h
    obtain ⟨E, -, -, hf⟩ := h.2
    have e : edgeGraph 1 [] = ⊥ := by ext u v; simp [edgeGraph]
    have hfree : (edgeGraph 1 []).Free (edgeGraph 2 E) := hf (1, []) (by simp)
    rw [e] at hfree
    exact hfree ⟨SimpleGraph.Copy.bot ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩⟩

end CSLibExtTest.Complexity.NPComplete.MaximumSubforestMemNP
