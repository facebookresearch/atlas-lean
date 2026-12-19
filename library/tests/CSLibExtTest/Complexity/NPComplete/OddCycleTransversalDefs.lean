/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OddCycleTransversalDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : OddCycleTransversalInstance) :
    oddCycleTransversalDec (bitEncode i) = true ↔ WellFormed i ∧ OddCycleTransversalFeasible i := by
  simp [oddCycleTransversalDec, bitDecode_bitEncode]

/-- The triangle on vertices `0, 1, 2`; bound `K`. -/
private abbrev triangle (K : ℕ) : OddCycleTransversalInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- Adjacency in the triangle: any two distinct vertices. -/
private theorem triangle_adj (K : ℕ) (a b : Fin 3) : (Graph (triangle K)).Adj a b ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Removing vertex `0` leaves the single edge `1 - 2`, which is bipartite. -/
private theorem triangle_one_feasible : OddCycleTransversalFeasible (triangle 1) := by
  refine ⟨{0}, by decide, ⟨SimpleGraph.Coloring.mk (fun v => if (v.1 : ℕ) = 1 then 0 else 1) ?_⟩⟩
  rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
  simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, triangle_adj] at huv
  have hu' : u ≠ 0 := by simpa using hu
  have hv' : v ≠ 0 := by simpa using hv
  fin_cases u <;> fin_cases v <;> simp_all

/-- With nothing removed, the triangle is not bipartite: two colors cannot separate three
pairwise adjacent vertices. -/
private theorem triangle_zero_infeasible : ¬ OddCycleTransversalFeasible (triangle 0) := by
  rintro ⟨S, hS, ⟨c⟩⟩
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
  subst hS0
  have mem : ∀ x : Fin 3, x ∈ (↑(∅ : Finset (Fin 3))ᶜ : Set (Fin 3)) := fun x => by simp
  have h01 := c.valid (v := ⟨0, mem 0⟩) (w := ⟨1, mem 1⟩) (by simp [triangle_adj])
  have h12 := c.valid (v := ⟨1, mem 1⟩) (w := ⟨2, mem 2⟩) (by simp [triangle_adj])
  have h02 := c.valid (v := ⟨0, mem 0⟩) (w := ⟨2, mem 2⟩) (by simp [triangle_adj])
  have := (c ⟨0, mem 0⟩).isLt
  have := (c ⟨1, mem 1⟩).isLt
  have := (c ⟨2, mem 2⟩).isLt
  simp only [ne_eq, Fin.ext_iff] at h01 h12 h02
  omega

/-- The decision problem accepts the encoding of `triangle 1`. -/
example : oddCycleTransversalDec (bitEncode (triangle 1)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, triangle_one_feasible⟩

/-- It rejects the encoding of the well-formed instance `triangle 0`. -/
example : WellFormed (triangle 0) ∧ oddCycleTransversalDec (bitEncode (triangle 0)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [oddCycleTransversalDec, bitDecode_bitEncode, triangle_zero_infeasible]⟩

/-- Malformed: a self-loop. The graph drops loops, so its single vertex is bipartite with
nothing removed, and `WellFormed` is what rejects the instance. -/
example : OddCycleTransversalFeasible (1, [(0, 0)], 0) ∧
    oddCycleTransversalDec (bitEncode ((1, [(0, 0)], 0) : OddCycleTransversalInstance)) =
      false := by
  have hw : ¬ WellFormed ((1, [(0, 0)], 0) : OddCycleTransversalInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨∅, by decide, ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {u v} h => ?_⟩⟩, ?_⟩
  · exact absurd (Subtype.ext (Subsingleton.elim (α := Fin 1) u.1 v.1)) h.ne
  · simp [oddCycleTransversalDec, bitDecode_bitEncode, hw]

/-- Malformed: an edge listed in both orientations, and an endpoint out of range. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 0) : OddCycleTransversalInstance) ∧
    ¬ WellFormed ((2, [(0, 2)], 0) : OddCycleTransversalInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : oddCycleTransversalDec [true] = false := by
  have h : bitDecode (α := OddCycleTransversalInstance) [true] = none := rfl
  simp [oddCycleTransversalDec, h]

end MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal
