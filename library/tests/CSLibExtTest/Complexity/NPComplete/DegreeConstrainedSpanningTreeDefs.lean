/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTree

open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DegreeConstrainedSpanningTreeInstance) :
    degreeConstrainedSpanningTreeDec (bitEncode i) = true ↔
      WellFormed i ∧ DegreeConstrainedSpanningTreeFeasible i := by
  simp [degreeConstrainedSpanningTreeDec, bitDecode_bitEncode]

/-- The path `0 — 1 — 2` with degree bound `K`. -/
private abbrev path (K : ℕ) : DegreeConstrainedSpanningTreeInstance :=
  (3, [(0, 1), (1, 2)], K)

/-- The path is connected. -/
private theorem path_connected : (edgeGraph 3 [(0, 1), (1, 2)]).Connected := by
  have h01 : (edgeGraph 3 [(0, 1), (1, 2)]).Adj 0 1 := by simp [edgeGraph]
  have h12 : (edgeGraph 3 [(0, 1), (1, 2)]).Adj 1 2 := by simp [edgeGraph]
  have r : ∀ v, (edgeGraph 3 [(0, 1), (1, 2)]).Reachable 0 v := by
    intro v
    fin_cases v
    · exact .refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact ⟨fun u v => (r u).symm.trans (r v)⟩

/-- With bound `2` the path is its own spanning tree: no vertex meets three of its two
edges. -/
private theorem path_feasible : DegreeConstrainedSpanningTreeFeasible (path 2) :=
  ⟨[(0, 1), (1, 2)], List.Sublist.refl _, by decide, rfl, path_connected,
    fun v _ ⟨D, hD, hlen, _⟩ => by have := hD.length_le; simp at this hlen; omega⟩

/-- The decision problem accepts the path with bound `2`. -/
example : degreeConstrainedSpanningTreeDec (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) := by unfold WellFormed; decide
  simp [degreeConstrainedSpanningTreeDec, bitDecode_bitEncode, hw, path_feasible]

/-- With bound `1` it is rejected: a spanning tree needs both edges, and both meet
vertex `1`. -/
example : WellFormed (path 1) ∧
    degreeConstrainedSpanningTreeDec (bitEncode (path 1)) = false := by
  have hf : ¬ DegreeConstrainedSpanningTreeFeasible (path 1) := by
    rintro ⟨T, hsub, -, hlen, -, hdeg⟩
    have : T = [(0, 1), (1, 2)] := hsub.eq_of_length (by rw [hlen]; rfl)
    subst this
    exact hdeg 1 (by decide) ⟨[(0, 1), (1, 2)], List.Sublist.refl _, rfl, by decide⟩
  exact ⟨by unfold WellFormed; decide, by simp [degreeConstrainedSpanningTreeDec,
    bitDecode_bitEncode, hf]⟩

/-- A spanning tree of three vertices needs `n - 1 = 2` edges, so a single edge offers
none. -/
example : ¬ DegreeConstrainedSpanningTreeFeasible (3, [(0, 1)], 5) := by
  rintro ⟨T, hsub, -, hlen, -, -⟩
  have := hsub.length_le
  simp at this hlen
  omega

/-- Malformed but feasible: the edge listed twice still gives the one-edge spanning tree of
two vertices; the decision problem rejects the instance only through `WellFormed`. -/
example : DegreeConstrainedSpanningTreeFeasible (2, [(0, 1), (0, 1)], 1) ∧
    degreeConstrainedSpanningTreeDec
      (bitEncode ((2, [(0, 1), (0, 1)], 1) : DegreeConstrainedSpanningTreeInstance)) =
        false := by
  have hw :
      ¬ WellFormed ((2, [(0, 1), (0, 1)], 1) : DegreeConstrainedSpanningTreeInstance) := by
    unfold WellFormed; decide
  have hconn : (edgeGraph 2 [(0, 1)]).Connected := by
    have h : (edgeGraph 2 [(0, 1)]).Adj 0 1 := by simp [edgeGraph]
    refine ⟨fun u v => ?_⟩
    fin_cases u <;> fin_cases v
    · exact .refl _
    · exact h.reachable
    · exact h.symm.reachable
    · exact .refl _
  refine ⟨⟨[(0, 1)], by simp, by decide, rfl, hconn, fun v _ ⟨D, hD, hlen, _⟩ => ?_⟩,
    by simp [degreeConstrainedSpanningTreeDec, bitDecode_bitEncode, hw]⟩
  have := hD.length_le
  simp at this hlen
  omega

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : degreeConstrainedSpanningTreeDec [true] = false := by
  have h : bitDecode (α := DegreeConstrainedSpanningTreeInstance) [true] = none := rfl
  simp [degreeConstrainedSpanningTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTree
