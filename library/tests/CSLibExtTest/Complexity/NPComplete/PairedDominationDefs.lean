/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PairedDominationDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PairedDomination

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PairedDominationInstance) :
    pairedDominationDec (bitEncode i) = true ↔ WellFormed i ∧ PairedDominationFeasible i := by
  simp [pairedDominationDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`; bound `K`. -/
private abbrev oneEdge (K : ℕ) : PairedDominationInstance := (2, [(0, 1)], K)

/-- Two disjoint edges `0 - 1` and `2 - 3`; bound `K`. -/
private abbrev twoEdges (K : ℕ) : PairedDominationInstance := (4, [(0, 1), (2, 3)], K)

/-- The two vertices of `oneEdge` are adjacent. -/
private theorem oneEdge_adj (K : ℕ) : (Graph (oneEdge K)).Adj 0 1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- In `twoEdges`, two vertices are adjacent exactly when they are distinct and in the same
pair. -/
private theorem twoEdges_adj (K : ℕ) (a b : Fin 4) :
    (Graph (twoEdges K)).Adj a b ↔ a ≠ b ∧ (a : ℕ) / 2 = (b : ℕ) / 2 := by
  fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Both vertices of the edge form a paired dominating set of size `2`. -/
private theorem oneEdge_feasible (K : ℕ) (hK : 2 ≤ K) : PairedDominationFeasible (oneEdge K) := by
  refine ⟨Finset.univ, by simpa using hK, fun v => Or.inl (by simp), ⊤, by simp, ?_⟩
  intro v _
  refine ⟨⟨1 - v, by have := v.isLt; show _ < 2; omega⟩, ?_, fun w hw => ?_⟩
  · dsimp only
    rw [SimpleGraph.Subgraph.top_adj]
    fin_cases v
    · exact oneEdge_adj K
    · exact (oneEdge_adj K).symm
  · dsimp only at hw
    rw [SimpleGraph.Subgraph.top_adj] at hw
    have hne := hw.ne
    fin_cases v <;> fin_cases w <;> simp_all

/-- `oneEdge 2` is well formed: a simple edge list, no isolated vertex, and `K = 2` even. -/
private theorem oneEdge_wellFormed : WellFormed (oneEdge 2) := by
  refine ⟨by decide, fun v => ?_, by decide, by decide⟩
  fin_cases v
  · exact ⟨1, oneEdge_adj 2⟩
  · exact ⟨0, (oneEdge_adj 2).symm⟩

/-- Each edge of `twoEdges` must lie inside a paired dominating set: a vertex of the set is
matched to its only neighbor, and some vertex of each edge dominates the other. So the set has
all four vertices, more than `K = 2`. -/
private theorem twoEdges_two_infeasible : ¬ PairedDominationFeasible (twoEdges 2) := by
  rintro ⟨S, hcard, hdom, M, hverts, hM⟩
  have partner : ∀ x y w : Fin 4, (Graph (twoEdges 2)).Adj x y →
      (Graph (twoEdges 2)).Adj x w → w = y := by
    intro x y w hxy hxw
    rw [twoEdges_adj] at hxy hxw
    simp only [ne_eq, Fin.ext_iff] at hxy hxw
    have := x.isLt; have := y.isLt; have := w.isLt
    rw [Fin.ext_iff]
    omega
  have key : ∀ x y, (Graph (twoEdges 2)).Adj x y → x ∈ S → y ∈ S := by
    intro x y hxy hx
    have hxv : x ∈ M.verts := by rw [hverts]; exact hx
    obtain ⟨w, hw, -⟩ := hM hxv
    have hyw := partner x y w hxy (M.adj_sub hw)
    subst hyw
    have := M.edge_vert hw.symm
    rw [hverts] at this
    exact this
  have both : ∀ a b : Fin 4, (Graph (twoEdges 2)).Adj a b →
      (a ∈ S ∨ ∃ u ∈ (S : Set (Fin 4)), (Graph (twoEdges 2)).Adj u a) → a ∈ S ∧ b ∈ S := by
    intro a b hab h
    rcases h with h | ⟨u, hu, hua⟩
    · exact ⟨h, key a b hab h⟩
    · have hub := partner a b u hab hua.symm
      subst hub
      exact ⟨key _ a hua hu, hu⟩
  obtain ⟨h0, h1⟩ := both 0 1 (by rw [twoEdges_adj]; decide) (hdom 0)
  obtain ⟨h2, h3⟩ := both 2 3 (by rw [twoEdges_adj]; decide) (hdom 2)
  have hsub : ({0, 1, 2, 3} : Finset (Fin 4)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  have h4 : ({0, 1, 2, 3} : Finset (Fin 4)).card = 4 := by decide
  have : S.card ≤ 2 := hcard
  omega

/-- The decision problem accepts the encoding of `oneEdge 2`. -/
example : pairedDominationDec (bitEncode (oneEdge 2)) = true :=
  (dec_bitEncode _).2 ⟨oneEdge_wellFormed, oneEdge_feasible 2 le_rfl⟩

/-- It rejects the encoding of the well-formed instance `twoEdges 2`. -/
example : WellFormed (twoEdges 2) ∧ pairedDominationDec (bitEncode (twoEdges 2)) = false := by
  refine ⟨⟨by decide, fun v => ?_, by decide, by decide⟩, by
    simp [pairedDominationDec, bitDecode_bitEncode, twoEdges_two_infeasible]⟩
  have hv : (v : ℕ) < 4 := v.isLt
  refine ⟨⟨if (v : ℕ) % 2 = 0 then v + 1 else v - 1, by show _ < 4; split <;> omega⟩, ?_⟩
  rw [twoEdges_adj, ne_eq, Fin.ext_iff]
  split <;> simp <;> omega

/-- Malformed: the odd bound `3`. Both vertices of the edge form a paired dominating set within
it, so the feasibility predicate alone accepts the instance; `WellFormed` rejects it. -/
example : PairedDominationFeasible (oneEdge 3) ∧
    pairedDominationDec (bitEncode (oneEdge 3)) = false := by
  have hw : ¬ WellFormed (oneEdge 3) := fun h => absurd h.2.2.2 (by decide)
  exact ⟨oneEdge_feasible 3 (by decide), by simp [pairedDominationDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the isolated vertex `2`. -/
example : ¬ WellFormed ((3, [(0, 1)], 2) : PairedDominationInstance) := by
  rintro ⟨-, hiso, -⟩
  obtain ⟨w, hw⟩ := hiso 2
  fin_cases w <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hw

/-- A lone continuation bit is a truncated instance encoding. -/
example : pairedDominationDec [true] = false := by
  have h : bitDecode (α := PairedDominationInstance) [true] = none := rfl
  simp [pairedDominationDec, h]

end MetaMathlibExt.Complexity.NPComplete.PairedDomination
