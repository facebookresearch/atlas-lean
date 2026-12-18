/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RomanDominationDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.RomanDomination

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two vertices joined by an edge, weight bound `K`. -/
private abbrev edge (K : ℕ) : RomanDominationInstance := (2, [(0, 1)], K)

/-- Two vertices without an edge, weight bound `1`. -/
private abbrev apart : RomanDominationInstance := (2, [], 1)

private theorem accepts_encoding (i : RomanDominationInstance) :
    romanDominationDec (bitEncode i) = true ↔ WellFormed i ∧ RomanDominationFeasible i := by
  simp [romanDominationDec, bitDecode_bitEncode]

private theorem rejects_undecodable (bits : List Bool)
    (h : bitDecode (α := RomanDominationInstance) bits = none) :
    romanDominationDec bits = false := by
  simp [romanDominationDec, h]

/-- A lone continuation bit is a truncated instance encoding. -/
example : romanDominationDec [true] = false :=
  rejects_undecodable [true] rfl

/-- Labeling the only vertex by one gives a Roman dominating labeling of weight one. -/
example :
    romanDominationDec (bitEncode ((1, [], 1) : RomanDominationInstance)) = true := by
  apply (accepts_encoding _).2
  refine ⟨?_, fun _ => 1, ?_, ?_, ?_⟩
  · unfold WellFormed
    decide
  · intro _
    exact Nat.le_succ 1
  · intro _ h
    exact (by decide : (1 : Nat) ≠ 0) h |>.elim
  · simp

/-- Label `2` on one end of the edge covers the other end, labeled `0`: weight `2`. -/
private theorem edge_feasible : RomanDominationFeasible (edge 2) := by
  refine ⟨fun v => if (v : ℕ) = 0 then 2 else 0, fun v => by dsimp only; split <;> omega, fun v hv => ?_,
    by simp⟩
  refine ⟨⟨0, by decide⟩, ?_, by simp⟩
  have : (v : ℕ) = 1 := by have := v.isLt; change _ < 2 at this; dsimp only at hv; split at hv <;> omega
  have hv1 : v = ⟨1, by decide⟩ := Fin.ext this
  subst hv1
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Without edges every vertex needs label `1` or more: weight `2` exceeds `1`. -/
private theorem apart_infeasible : ¬ RomanDominationFeasible apart := by
  rintro ⟨f, -, h0, hs⟩
  have pos : ∀ v, 1 ≤ f v := fun v => by
    by_contra hv
    obtain ⟨u, hu, -⟩ := h0 v (by omega)
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu
  change ∑ v : Fin 2, f v ≤ 1 at hs
  rw [Fin.sum_univ_two] at hs
  have := pos 0
  have := pos 1
  omega

/-- The decision problem accepts the encoding of the edge with bound `2`. -/
example : romanDominationDec (bitEncode (edge 2)) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, edge_feasible⟩

/-- It rejects the encoding of the well-formed instance `apart`. -/
example : WellFormed apart ∧ romanDominationDec (bitEncode apart) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [romanDominationDec, bitDecode_bitEncode, apart_infeasible]

/-- Malformed: an edge listed in both orientations, a loop, or an endpoint out of range. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : RomanDominationInstance) ∧
    ¬ WellFormed ((2, [(0, 0)], 2) : RomanDominationInstance) ∧
    ¬ WellFormed ((2, [(0, 2)], 2) : RomanDominationInstance) := by
  unfold WellFormed; decide

end MetaMathlibExt.Complexity.NPComplete.RomanDomination
