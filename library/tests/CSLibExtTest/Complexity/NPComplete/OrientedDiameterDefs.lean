/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientedDiameterDefs

namespace MetaMathlibExt.Complexity.NPComplete.OrientedDiameter

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : OrientedDiameterInstance) :
    orientedDiameterDec (bitEncode i) = true ↔ WellFormed i ∧ OrientedDiameterFeasible i := by
  simp [orientedDiameterDec, bitDecode_bitEncode]

/-- The digraph with no arc. -/
private def noArcs (n : ℕ) : Digraph (Fin n) := ⟨fun _ _ => False⟩

/-- Within one step, `v` is reachable from `u` exactly when `u = v` or `u → v` is an arc. -/
private theorem reachWithin_one {n : ℕ} (D : Digraph (Fin n)) (u v : Fin n) :
    ReachWithin D 1 u v → u = v ∨ D.Adj u v := by
  rintro ⟨p, h0, h1, hstep⟩
  have := hstep 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at this
  rw [h0, show (1 : Fin (1 + 1)) = Fin.last 1 from rfl, h1] at this
  exact this

/-- One vertex and no edge, with bound `1`, has diameter `0` without arcs. -/
private theorem one_feasible :
    OrientedDiameterFeasible ((1, [], 1) : OrientedDiameterInstance) :=
  ⟨noArcs 1, ⟨fun _ _ h => h.elim,
    fun _ _ h => by simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩, fun u v =>
    ⟨fun _ => u, rfl, Subsingleton.elim _ _, fun _ => Or.inl rfl⟩⟩

/-- An orientation of the single edge `0 - 1` has one arc, so one of the two vertices does not
reach the other in one step. -/
private theorem edge_not_feasible :
    ¬ OrientedDiameterFeasible ((2, [(0, 1)], 1) : OrientedDiameterInstance) := by
  rintro ⟨D, ⟨-, hor⟩, hreach⟩
  have h01 := (reachWithin_one D _ _ (hreach 0 1)).resolve_left (by decide)
  have h10 := (reachWithin_one D _ _ (hreach 1 0)).resolve_left (by decide)
  rcases hor 0 1 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) with ⟨-, h⟩ | ⟨-, h⟩
  · exact h h10
  · exact h h01

/-- The decision problem accepts one vertex with bound `1`. -/
example : orientedDiameterDec (bitEncode ((1, [], 1) : OrientedDiameterInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, one_feasible⟩

/-- It rejects the single edge with bound `1`, a well-formed instance: no orientation of a
bridge is strongly connected. -/
example : WellFormed ((2, [(0, 1)], 1) : OrientedDiameterInstance) ∧
    orientedDiameterDec (bitEncode ((2, [(0, 1)], 1) : OrientedDiameterInstance)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [orientedDiameterDec, bitDecode_bitEncode, edge_not_feasible]⟩

/-- It rejects one vertex with bound `0`: every vertex reaches itself in zero steps, and only the
requirement `0 < K` rejects it. -/
example : OrientedDiameterFeasible ((1, [], 0) : OrientedDiameterInstance) ∧
    orientedDiameterDec (bitEncode ((1, [], 0) : OrientedDiameterInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 0) : OrientedDiameterInstance) := by unfold WellFormed; decide
  exact ⟨⟨noArcs 1, ⟨fun _ _ h => h.elim,
    fun _ _ h => by simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩, fun u v =>
    ⟨fun _ => u, rfl, Subsingleton.elim _ _, fun t => t.elim0⟩⟩, by
    simp [orientedDiameterDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : orientedDiameterDec [true] = false := by
  have h : bitDecode (α := OrientedDiameterInstance) [true] = none := rfl
  simp [orientedDiameterDec, h]

end MetaMathlibExt.Complexity.NPComplete.OrientedDiameter
