/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingCyclePlanarBiconnectedDefs
import CSLibExtTest.Complexity.NPComplete.CompleteGraphFourPlanar
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DominatingCyclePlanarBiconnected

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet
open MetaMathlibExt.Complexity.NPComplete.CompleteGraphFour (triangle_isPlanar)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DominatingSetInstance) :
    dominatingCyclePlanarBiconnectedDec (bitEncode i) = true ↔ WellFormed i ∧ DominatingCycleFeasible i := by
  simp [dominatingCyclePlanarBiconnectedDec, bitDecode_bitEncode]

/-- A graph on two vertices has no cycle, since a cycle visits at least three vertices. -/
example : ¬ DominatingCycleFeasible ((2, [(0, 1)], 5) : DominatingSet.DominatingSetInstance) := by
  rintro ⟨c, -, -⟩
  have h3 := c.isCycle.three_le_length
  have hle := c.isCycle.support_nodup.length_le_card
  simp [SimpleGraph.Walk.length_support] at hle
  omega

/-- The bound `0` is malformed. -/
example :
    dominatingCyclePlanarBiconnectedDec (bitEncode ((3, [], 0) : DominatingSet.DominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((3, [], 0) : DominatingSet.DominatingSetInstance) := fun h => absurd h.2.1 (by decide)
  simp [dominatingCyclePlanarBiconnectedDec, bitDecode_bitEncode, hw]

/-- A graph on one vertex is not `2`-vertex-connected, so it is malformed. -/
example : ¬ WellFormed ((1, [], 1) : DominatingSet.DominatingSetInstance) := by
  rintro ⟨-, -, -, h, -⟩
  simp at h

/-- The triangle `0 - 1 - 2`, with bound `3`. -/
private abbrev triangle : DominatingSetInstance := (3, [(0, 1), (1, 2), (0, 2)], 3)

/-- Any two distinct vertices of the triangle are adjacent. -/
private theorem triangle_adj (u v : Fin 3) : (Graph triangle).Adj u v ↔ u ≠ v := by
  fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Removing at most one vertex leaves the triangle connected, so it is 2-connected. -/
private theorem triangle_vertexConnected : (Graph triangle).IsVertexConnected 2 := by
  refine ⟨by simp, fun S hS => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin 3, v ∉ S := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (fun v (_ : v ∈ (Finset.univ : Finset (Fin 3))) => h v)
    simp at this
    omega
  have : Nonempty ↥((S : Set (Fin 3))ᶜ) := ⟨⟨v, hv⟩⟩
  refine ⟨fun a b => ?_⟩
  by_cases hab : a = b
  · rw [hab]
  · exact SimpleGraph.Adj.reachable (by
      simpa [triangle_adj] using fun h => hab (Subtype.ext h))

/-- The cycle `0 → 1 → 2 → 0` of the triangle. -/
private def triangleCycle : SimpleGraph.Cycle (Graph triangle) where
  base := 0
  walk := .cons ((triangle_adj 0 1).2 (by decide)) (.cons ((triangle_adj 1 2).2 (by decide))
    (.cons ((triangle_adj 2 0).2 (by decide)) .nil))
  isCycle := by
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    refine ⟨?_, by simp, ?_⟩ <;>
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
      decide

/-- The triangle is planar and 2-connected, and its own cycle dominates it. -/
example : dominatingCyclePlanarBiconnectedDec (bitEncode triangle) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold DominatingSet.WellFormed; decide, by decide,
    triangle_isPlanar, triangle_vertexConnected⟩, triangleCycle, le_rfl,
    fun v => Or.inl (by fin_cases v <;> decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : dominatingCyclePlanarBiconnectedDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingCyclePlanarBiconnectedDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingCyclePlanarBiconnected
