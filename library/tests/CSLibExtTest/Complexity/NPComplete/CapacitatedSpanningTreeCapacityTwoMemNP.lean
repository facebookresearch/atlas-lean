/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CapacitatedSpanningTreeCapacityTwoMemNP

/-!
# Boundary cases for the capacity-two verifier

The same verifier accepts a singleton with arbitrary root requirement, rejects a missing
requirement entry, and rejects an undecodable word, on certificates within its bound.
-/

namespace CSLibExtTest.Complexity.NPComplete.CapacitatedSpanningTreeCapacityTwoMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTreeCapacityTwo
open MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTree (CapacitatedSpanningTreeInstance)

private def single (r : List ℕ) : List Bool :=
  bitEncode ((1, [], 0, r, 0) : CapacitatedSpanningTreeInstance)

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∀ k : ℕ, ∃ w : List Bool, w.length ≤ p.eval (single [k]).length ∧ V (single [k], w)) ∧
    ∀ x ∈ [single [], [true]], ¬∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) := by
  classical
  obtain ⟨p, V, hV, h⟩ := capacitatedSpanningTreeCapacityTwo_mem_NP
  refine ⟨p, V, hV, fun k => (h _).mp ?_, fun x hx => ?_⟩
  · simp only [single, capacitatedSpanningTreeCapacityTwoDec, bitDecode_bitEncode,
      decide_eq_true_eq]
    refine ⟨?_, Nat.zero_lt_one, ⊥, bot_le, .of_subsingleton, by simp, by simp⟩
    simp [WellFormed, MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTree.WellFormed,
      MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTree.endpoints]
  · rw [← h]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp [single, capacitatedSpanningTreeCapacityTwoDec, WellFormed,
        MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTree.WellFormed]
    · exact Bool.false_ne_true

end CSLibExtTest.Complexity.NPComplete.CapacitatedSpanningTreeCapacityTwoMemNP
