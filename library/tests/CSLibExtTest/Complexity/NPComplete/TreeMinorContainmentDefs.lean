/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TreeMinorContainmentDefs

namespace MetaMathlibExt.Complexity.NPComplete.TreeMinorContainment

open GraphMinorTesting
  (GraphMinorTestingInstance hostGraph patternGraph GraphMinorTestingFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : GraphMinorTestingInstance) :
    treeMinorContainmentDec (bitEncode i) = true ↔ WellFormed i ∧ GraphMinorTestingFeasible i := by
  simp [treeMinorContainmentDec, bitDecode_bitEncode]

/-- One minor step never adds a vertex. -/
private theorem card_le_of_step {H G : MetaMathlibExt.FinGraph}
    (h : MetaMathlibExt.MinorStep H G) : Nat.card H.V ≤ Nat.card G.V := by
  have := H.fin
  have := G.fin
  cases h with
  | iso e => exact (Nat.card_congr e.toEquiv).le
  | deleteVertex f => exact Nat.card_le_card_of_injective f f.injective
  | deleteEdge e => exact (Nat.card_congr e).le
  | contractEdge f hsurj => exact Nat.card_le_card_of_surjective f hsurj

/-- A minor has at most as many vertices as the graph it comes from. -/
private theorem card_le_of_isMinor {H G : MetaMathlibExt.FinGraph}
    (h : MetaMathlibExt.IsMinor H G) : Nat.card H.V ≤ Nat.card G.V := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (card_le_of_step hs)

/-- Contracting the edge `0 - 1` of `G` gives the one-vertex graph `H`. -/
private theorem contract_feasible (E : List (ℕ × ℕ)) (h01 : (0, 1) ∈ E) :
    GraphMinorTestingFeasible (2, E, 1, []) := by
  refine MetaMathlibExt.IsMinor.of_step (.contractEdge _ _ (fun (_ : Fin 2) => (0 : Fin 1))
    (fun _ => ⟨(0 : Fin 2), Subsingleton.elim (α := Fin 1) _ _⟩) (0 : Fin 2) (1 : Fin 2) ?_
    (by show (0 : Fin 2) ≠ 1; decide) rfl ?_ ?_)
  · show (Cslib.Complexity.Karp.edgeGraph 2 E).Adj 0 1
    simp [Cslib.Complexity.Karp.edgeGraph, h01]
  · intro x y _
    change Fin 2 at x y
    change x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    fin_cases x <;> fin_cases y <;> decide
  · intro u v
    change Fin 1 at u v
    obtain rfl : u = v := Subsingleton.elim _ _
    simp [patternGraph]

/-- The one-vertex graph is a tree. -/
private theorem point_isTree : (Cslib.Complexity.Karp.edgeGraph 1 []).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hset : (Cslib.Complexity.Karp.edgeGraph 1 []).edgeSet = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ a b => simp [Cslib.Complexity.Karp.edgeGraph]
  exact ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩, by rw [hset]; simp⟩

/-- The single edge `0 - 1` is a tree. -/
private theorem edge_isTree : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hadj : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).Adj 0 1 := by
    simp [Cslib.Complexity.Karp.edgeGraph]
  have hset : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).edgeSet = {s(0, 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b => fin_cases a <;> fin_cases b <;> simp [Cslib.Complexity.Karp.edgeGraph]
  refine ⟨⟨fun u v => ?_⟩, ?_⟩
  · fin_cases u <;> fin_cases v
    · rfl
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · rfl
  · rw [hset]
    simp

/-- The single edge `0 - 1` as `G`, and the one-vertex tree as `H`. -/
private abbrev yes : GraphMinorTestingInstance := (2, [(0, 1)], 1, [])

/-- The instance `yes` is well formed: both graphs are trees. -/
private theorem yes_wellFormed : WellFormed yes :=
  ⟨by unfold GraphMinorTesting.WellFormed; decide, edge_isTree, point_isTree⟩

/-- Contracting the edge of `G` gives `H`, so `yes` is accepted. -/
example : treeMinorContainmentDec (bitEncode yes) = true := by
  simp [treeMinorContainmentDec, bitDecode_bitEncode, yes_wellFormed,
    contract_feasible [(0, 1)] (by simp)]

/-- The one-vertex tree as `G`, and the single edge as `H`. -/
private abbrev no : GraphMinorTestingInstance := (1, [], 2, [(0, 1)])

/-- The instance `no` is well formed: both graphs are trees. -/
private theorem no_wellFormed : WellFormed no :=
  ⟨by unfold GraphMinorTesting.WellFormed; decide, point_isTree, edge_isTree⟩

/-- A minor never has more vertices than its host, so `no` is infeasible. -/
private theorem no_not_feasible : ¬ GraphMinorTestingFeasible no := by
  intro h
  have := card_le_of_isMinor h
  simp [hostGraph, patternGraph] at this

/-- The instance `no` is rejected although it is well formed. -/
example : treeMinorContainmentDec (bitEncode no) = false := by
  simp [treeMinorContainmentDec, bitDecode_bitEncode, no_not_feasible]

/-- Two vertices without an edge do not form a tree. -/
private theorem pair_not_isTree : ¬ (Cslib.Complexity.Karp.edgeGraph 2 []).IsTree := by
  intro h
  obtain ⟨p⟩ := h.1.preconnected 0 1
  cases p with
  | cons h _ => simp [Cslib.Complexity.Karp.edgeGraph] at h

/-- Malformed: the host graph is disconnected, so it is not a tree. -/
example : ¬ WellFormed (2, [], 1, []) := fun h => pair_not_isTree h.2.1

/-- Malformed: the pattern graph is disconnected, so it is not a tree. -/
example : ¬ WellFormed (2, [(0, 1)], 2, []) := fun h => pair_not_isTree h.2.2

/-- Well-formedness matters: listing the host edge twice keeps the instance feasible, and only
well-formedness rejects it. -/
example : GraphMinorTestingFeasible (2, [(0, 1), (0, 1)], 1, []) ∧
    treeMinorContainmentDec
      (bitEncode ((2, [(0, 1), (0, 1)], 1, []) : GraphMinorTestingInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (0, 1)], 1, []) : GraphMinorTestingInstance) := by
    rintro ⟨h, -⟩
    revert h
    unfold GraphMinorTesting.WellFormed
    decide
  exact ⟨contract_feasible _ (by simp), by simp [treeMinorContainmentDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : treeMinorContainmentDec [true] = false := by
  have h : bitDecode (α := GraphMinorTestingInstance) [true] = none := rfl
  simp [treeMinorContainmentDec, h]

end MetaMathlibExt.Complexity.NPComplete.TreeMinorContainment
