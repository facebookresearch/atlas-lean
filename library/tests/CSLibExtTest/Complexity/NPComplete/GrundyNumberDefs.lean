/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GrundyNumberDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.GrundyNumber

open GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The edge on two vertices with bound `K`. -/
private abbrev edge (K : ℕ) : GraphColoringInstance := (2, [(0, 1)], K)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : GraphColoringInstance) :
    grundyNumberDec (bitEncode i) = true ↔ WellFormed i ∧ GrundyNumberFeasible i := by
  simp [grundyNumberDec, bitDecode_bitEncode]

/-- Colour vertex `v` of the edge by `v + 1`. -/
private def edgeColoring : (Graph (edge 2)).Coloring ℕ :=
  SimpleGraph.Coloring.mk (fun v => (v : ℕ) + 1) fun {u v} h huv =>
    (Graph (edge 2)).ne_of_adj h (Fin.ext (by simpa using huv))

/-- `edgeColoring` colours `v` by `v + 1`. -/
private theorem edgeColoring_apply (v : Fin 2) : edgeColoring v = (v : ℕ) + 1 := rfl

/-- The colours `1, 2` on the edge form a Grundy colouring with `2` colours. -/
private theorem edge_grundy : IsGrundyColoring 2 edgeColoring := by
  have adj10 : (Graph (edge 2)).Adj 1 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨fun v => ?_, fun j hj h1 => ?_, fun v i hi h1 => ?_⟩
  · fin_cases v <;> exact ⟨by decide, by decide⟩
  · obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · fin_cases v
    · rw [edgeColoring_apply] at hi
      simp at hi
      omega
    · rw [edgeColoring_apply] at hi
      simp at hi
      obtain rfl : i = 1 := by omega
      exact ⟨0, adj10, rfl⟩

/-- The decision problem accepts the edge with bound `2`. -/
example : grundyNumberDec (bitEncode (edge 2)) = true := by
  have hw : WellFormed (edge 2) := ⟨by unfold GraphColoring.WellFormed; decide, by decide⟩
  have hf : GrundyNumberFeasible (edge 2) := ⟨2, le_rfl, edgeColoring, edge_grundy⟩
  simp [grundyNumberDec, bitDecode_bitEncode, hw, hf]

/-- Without edges a vertex of colour `2` would need a neighbour of colour `1`. -/
private theorem isolated_infeasible :
    ¬ GrundyNumberFeasible ((2, [], 2) : GraphColoringInstance) := by
  rintro ⟨k, hk, c, -, hused, hgreedy⟩
  change 2 ≤ k at hk
  obtain ⟨v, hv⟩ := hused 2 hk (by decide)
  obtain ⟨u, hu, -⟩ := hgreedy v 1 (by omega) le_rfl
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu

/-- The decision problem rejects the well-formed isolated pair with bound `2`. -/
example : WellFormed ((2, [], 2) : GraphColoringInstance) ∧
    grundyNumberDec (bitEncode ((2, [], 2) : GraphColoringInstance)) = false := by
  refine ⟨⟨by unfold GraphColoring.WellFormed; decide, by decide⟩, ?_⟩
  simp [grundyNumberDec, bitDecode_bitEncode, isolated_infeasible]

/-- With bound `0` the one-colour colouring of an edgeless graph is a Grundy colouring. -/
private theorem bound_zero_feasible :
    GrundyNumberFeasible ((2, [], 0) : GraphColoringInstance) := by
  refine ⟨1, Nat.zero_le _,
    SimpleGraph.Coloring.mk (fun _ => 1) fun h => by
      simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h, fun _ => ⟨le_rfl, le_rfl⟩,
    fun j hj h1 => ⟨0, by change 1 = j; omega⟩, fun v i hi h1 => ?_⟩
  change i < 1 at hi
  omega

/-- Well-formedness requires a positive bound, so the decision problem rejects bound `0`. -/
example : ¬ WellFormed ((2, [], 0) : GraphColoringInstance) ∧
    grundyNumberDec (bitEncode ((2, [], 0) : GraphColoringInstance)) = false := by
  have hw : ¬ WellFormed ((2, [], 0) : GraphColoringInstance) := fun h => absurd h.2 (by decide)
  exact ⟨hw, by simp [grundyNumberDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an edge listed in both directions. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : GraphColoringInstance) :=
  fun h => absurd h.1 (by unfold GraphColoring.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : grundyNumberDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [grundyNumberDec, h]

end MetaMathlibExt.Complexity.NPComplete.GrundyNumber
