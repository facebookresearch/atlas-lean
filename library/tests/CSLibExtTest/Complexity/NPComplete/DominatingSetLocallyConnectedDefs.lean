/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetLocallyConnectedDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetLocallyConnected

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DominatingSetInstance) :
    dominatingSetLocallyConnectedDec (bitEncode i) = true ↔ WellFormed i ∧ DominatingSetFeasible i := by
  simp [dominatingSetLocallyConnectedDec, bitDecode_bitEncode]

/-- The triangle `0 - 1 - 2`, with the bound `1`. -/
private abbrev triangle : DominatingSet.DominatingSetInstance := (3, [(0, 1), (1, 2), (2, 0)], 1)

/-- The neighbors of each vertex of the triangle are adjacent, so the triangle is locally
connected, and any vertex dominates it. -/
example : dominatingSetLocallyConnectedDec (bitEncode triangle) = true := by
  have hadj : ∀ a b : Fin 3, a ≠ b → (DominatingSet.Graph triangle).Adj a b := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph]
  refine (dec_bitEncode _).2 ⟨⟨by unfold DominatingSet.WellFormed; decide, by decide, by decide,
    fun v => ?_⟩, {0}, by simp, fun v => ?_⟩
  · have : Nonempty ((DominatingSet.Graph triangle).neighborSet v) :=
      ⟨⟨v + 1, hadj v (v + 1) (by fin_cases v <;> decide)⟩⟩
    refine ⟨fun a b => ?_⟩
    by_cases h : a = b
    · rw [h]
    · exact SimpleGraph.Adj.reachable (by simpa using hadj a b fun h' => h (Subtype.ext h'))
  · by_cases hv : v = 0
    · exact Or.inl (by simp [hv])
    · exact Or.inr ⟨0, by simp, hadj 0 v (Ne.symm hv)⟩

/-- An isolated vertex has no neighbors, so one vertex is not locally connected: it is malformed
here although it dominates itself. -/
example :
    DominatingSet.DominatingSetFeasible ((1, [], 1) : DominatingSet.DominatingSetInstance) ∧
      dominatingSetLocallyConnectedDec (bitEncode ((1, [], 1) : DominatingSet.DominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 1) : DominatingSet.DominatingSetInstance) := by
    rintro ⟨-, -, -, h⟩
    obtain ⟨⟨w, hw⟩⟩ := (h 0).nonempty
    simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at hw
  exact ⟨⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩,
    by simp [dominatingSetLocallyConnectedDec, bitDecode_bitEncode, hw]⟩

/-- A bound above the number of vertices is malformed. -/
example : ¬ WellFormed ((1, [], 2) : DominatingSet.DominatingSetInstance) := fun h => absurd h.2.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : dominatingSetLocallyConnectedDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetLocallyConnectedDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetLocallyConnected
