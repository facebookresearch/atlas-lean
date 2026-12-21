/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumSubforestDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumSubforest

open InducedSubgraphWithPropertyPi (SimpleEdgeList)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MaximumSubforestInstance) :
    maximumSubforestDec (bitEncode i) = true ↔ WellFormed i ∧ MaximumSubforestFeasible i := by
  simp [maximumSubforestDec, bitDecode_bitEncode]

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

/-- The path `0 - 1 - 2` is a tree. -/
private theorem path_isTree : (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hset : (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).edgeSet =
      {s(0, 1), s(1, 2)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b => fin_cases a <;> fin_cases b <;> simp [Cslib.Complexity.Karp.edgeGraph]
  have r0 : ∀ w : Fin 3, (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).Reachable 0 w := by
    have h01 : (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).Adj 0 1 := by
      simp [Cslib.Complexity.Karp.edgeGraph]
    have h12 : (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).Adj 1 2 := by
      simp [Cslib.Complexity.Karp.edgeGraph]
    intro w
    fin_cases w
    · rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  refine ⟨⟨fun u v => (r0 u).symm.trans (r0 v)⟩, ?_⟩
  rw [hset, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  simp

/-- A graph on two vertices contains no copy of the three-vertex path. -/
private theorem path_free (E : List (ℕ × ℕ)) :
    (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).Free
      (Cslib.Complexity.Karp.edgeGraph 2 E) := by
  rintro ⟨f⟩
  have h := Fintype.card_le_of_injective f f.injective
  simp at h

/-- The single edge `0 - 1`, excluding the three-vertex path, asking for one edge. -/
private abbrev yes : MaximumSubforestInstance := (2, [(0, 1)], [(3, [(0, 1), (1, 2)])], 1)

/-- The single-edge instance excluding the three-vertex path is well formed. -/
private theorem yes_wellFormed : WellFormed yes := by
  refine ⟨by unfold SimpleEdgeList; decide, edge_isTree, ?_, by decide⟩
  intro T hT
  rw [List.mem_singleton.mp hT]
  exact ⟨by unfold SimpleEdgeList; decide, path_isTree⟩

/-- Keeping the edge leaves a graph with no three-vertex path. -/
private theorem yes_feasible : MaximumSubforestFeasible yes := by
  refine ⟨[(0, 1)], List.Sublist.refl _, le_rfl, fun T hT => ?_⟩
  rw [List.mem_singleton.mp hT]
  exact path_free _

/-- The single-edge instance excluding the three-vertex path is accepted. -/
example : maximumSubforestDec (bitEncode yes) = true := by
  simp [maximumSubforestDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- The single edge `0 - 1`, excluding the single edge, asking for one edge. -/
private abbrev no : MaximumSubforestInstance := (2, [(0, 1)], [(2, [(0, 1)])], 1)

/-- The single-edge instance excluding the single edge is well formed. -/
private theorem no_wellFormed : WellFormed no := by
  refine ⟨by unfold SimpleEdgeList; decide, edge_isTree, ?_, by decide⟩
  intro T hT
  rw [List.mem_singleton.mp hT]
  exact ⟨by unfold SimpleEdgeList; decide, edge_isTree⟩

/-- Any kept edge is a copy of the excluded edge, so the instance is infeasible. -/
private theorem no_not_feasible : ¬ MaximumSubforestFeasible no := by
  rintro ⟨E', hs, hlen, hfree⟩
  have hE : E' = [(0, 1)] := hs.eq_of_length (le_antisymm hs.length_le (by simpa using hlen))
  subst hE
  exact hfree (2, [(0, 1)]) (by simp) (SimpleGraph.IsContained.refl _)

/-- The instance excluding the single edge is rejected although it is well formed. -/
example : maximumSubforestDec (bitEncode no) = false := by
  simp [maximumSubforestDec, bitDecode_bitEncode, no_not_feasible]

/-- The edge `0 - 1` listed twice, excluding the three-vertex path, asking for two edges. -/
private abbrev doubled : MaximumSubforestInstance :=
  (2, [(0, 1), (0, 1)], [(3, [(0, 1), (1, 2)])], 2)

/-- List entries are counted: keeping both copies meets the bound two with one edge. -/
private theorem doubled_feasible : MaximumSubforestFeasible doubled := by
  refine ⟨[(0, 1), (0, 1)], List.Sublist.refl _, le_rfl, fun T hT => ?_⟩
  rw [List.mem_singleton.mp hT]
  exact path_free _

/-- A repeated edge makes the instance malformed. -/
private theorem doubled_not_wellFormed : ¬ WellFormed doubled := by
  rintro ⟨h, -⟩
  revert h
  unfold SimpleEdgeList
  decide

/-- Well-formedness matters: the feasible instance with a repeated edge is rejected. -/
example : maximumSubforestDec (bitEncode doubled) = false := by
  simp [maximumSubforestDec, bitDecode_bitEncode, doubled_not_wellFormed]

/-- Malformed: the bound is zero. -/
example : ¬ WellFormed (2, [(0, 1)], [], 0) := by
  rintro ⟨-, -, -, h⟩
  exact absurd h (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumSubforestDec [true] = false := by
  have h : bitDecode (α := MaximumSubforestInstance) [true] = none := rfl
  simp [maximumSubforestDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumSubforest
