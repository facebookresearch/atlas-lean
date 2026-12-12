/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DomaticNumberFixedKDefs

namespace MetaMathlibExt.Complexity.NPComplete.DomaticNumberFixedK

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of graphs that are well formed and
feasible once the fixed bound `K` is attached. -/
example (K : ℕ) (i : DomaticNumberFixedKInstance) :
    domaticNumberFixedKDec K (bitEncode i) = true ↔
      DomaticNumber.WellFormed (withBound K i) ∧
        DomaticNumber.DomaticNumberFeasible (withBound K i) := by
  simp [domaticNumberFixedKDec, bitDecode_bitEncode]

/-- The instance is a bare graph; the bound is the parameter `K`. -/
example : withBound 3 (2, [(0, 1)]) = (2, [(0, 1)], 3) := rfl

/-- Each endpoint of an edge dominates the edge, so the two singletons are a domatic partition. -/
private theorem edge_feasible :
    DomaticNumber.DomaticNumberFeasible
      ((2, [(0, 1)], 2) : DomaticNumber.DomaticNumberInstance) := by
  refine ⟨2, le_rfl, fun v => v, fun j => ?_⟩
  unfold SimpleGraph.IsDominating
  simp only [Set.mem_ofPred_eq, DomaticNumber.Graph, Cslib.Complexity.Karp.edgeGraph,
    SimpleGraph.fromRel_adj]
  revert j
  decide

/-- With `K = 2` the decision problem accepts the edge. -/
example : domaticNumberFixedKDec 2 (bitEncode ((2, [(0, 1)]) : DomaticNumberFixedKInstance)) =
    true := by
  have hw : DomaticNumber.WellFormed (withBound 2 (2, [(0, 1)])) := by
    unfold DomaticNumber.WellFormed withBound; decide
  have hf : DomaticNumber.DomaticNumberFeasible (withBound 2 (2, [(0, 1)])) := edge_feasible
  simp [domaticNumberFixedKDec, bitDecode_bitEncode, hw, hf]

/-- Without edges a dominating set contains every vertex, so two disjoint ones do not exist. -/
private theorem isolated_infeasible :
    ¬ DomaticNumber.DomaticNumberFeasible ((2, [], 2) : DomaticNumber.DomaticNumberInstance) := by
  rintro ⟨k, hk, c, h⟩
  change 2 ≤ k at hk
  obtain ⟨j, hj⟩ : ∃ j : Fin k, c 0 ≠ j := by
    by_cases h0 : (c 0 : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => h0 (congrArg Fin.val e)⟩
  rcases h j 0 with h1 | ⟨u, -, hu⟩
  · exact hj h1
  · simp [DomaticNumber.Graph, Cslib.Complexity.Karp.edgeGraph] at hu

/-- With `K = 2` the decision problem rejects the well-formed isolated pair. -/
example : DomaticNumber.WellFormed (withBound 2 (2, [])) ∧
    domaticNumberFixedKDec 2 (bitEncode ((2, []) : DomaticNumberFixedKInstance)) = false := by
  refine ⟨by unfold DomaticNumber.WellFormed withBound; decide, ?_⟩
  have hf : ¬ DomaticNumber.DomaticNumberFeasible (withBound 2 (2, [])) := isolated_infeasible
  simp [domaticNumberFixedKDec, bitDecode_bitEncode, hf]

/-- With `K = 0` one class is a domatic partition, but the bound is malformed. -/
example : DomaticNumber.DomaticNumberFeasible (withBound 0 (2, [])) ∧
    domaticNumberFixedKDec 0 (bitEncode ((2, []) : DomaticNumberFixedKInstance)) = false := by
  have hw : ¬ DomaticNumber.WellFormed (withBound 0 (2, [])) := by
    unfold DomaticNumber.WellFormed withBound; decide
  exact ⟨⟨1, Nat.zero_le _, fun _ => 0, fun _ _ => Or.inl (Subsingleton.elim _ _)⟩,
    by simp [domaticNumberFixedKDec, bitDecode_bitEncode, hw]⟩

/-- The same graph is malformed once `K` exceeds its number of vertices. -/
example : ¬ DomaticNumber.WellFormed (withBound 3 (2, [(0, 1)])) := by
  unfold DomaticNumber.WellFormed withBound; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example (K : ℕ) : domaticNumberFixedKDec K [true] = false := by
  have h : bitDecode (α := DomaticNumberFixedKInstance) [true] = none := rfl
  simp [domaticNumberFixedKDec, h]

end MetaMathlibExt.Complexity.NPComplete.DomaticNumberFixedK
