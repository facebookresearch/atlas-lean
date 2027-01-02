/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPiHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# Tests for the reduction to INDUCED SUBGRAPH WITH PROPERTY Π
-/

namespace MetaMathlibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPi

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding

example (Φ : GraphProperty) (h : IsHereditary Φ) (hn : IsNontrivial Φ) (hp : propertyDec Φ ∈ P) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (inducedSubgraphWithPropertyPiDec Φ) :=
  satDec_polyManyOneRed_inducedSubgraphWithPropertyPi Φ h hn hp

/-! ### Edgeless graphs: all hypotheses hold, and the problem is INDEPENDENT SET -/

private def edgeless : GraphProperty := fun _ G => G = ⊥

private theorem edgeless_hereditary : IsHereditary edgeless := by
  rintro m n _ f rfl
  exact SimpleGraph.comap_bot f

private theorem edgeless_nontrivial : IsNontrivial edgeless := by
  refine ⟨fun m => ⟨m, le_rfl, ⊥, rfl⟩, fun m => ⟨m + 2, by omega, ⊤, fun h => ?_⟩⟩
  have h' : (⊤ : SimpleGraph (Fin (m + 2))).Adj 0 1 := by simp
  rw [h] at h'
  exact h'

private theorem edgeless_poly : propertyDec edgeless ∈ P := by
  have h := PolyRaw.decodeElim (α := ℕ × Edges)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)))
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.length) (PolyRaw.const 0))
      PolyRaw.natEq) false
  change IsPolyTime (propertyDec edgeless)
  convert h using 1
  funext x
  rw [propertyDec]
  cases hx : bitDecode (α := ℕ × Edges) x with
  | none => rfl
  | some g =>
    obtain ⟨n, es⟩ := g
    simp only [Option.elim_some, List.length_eq_zero_iff, decide_eq_decide]
    constructor
    · rintro ⟨hs, h⟩
      refine List.eq_nil_iff_forall_not_mem.mpr fun e he => ?_
      obtain ⟨hu, hv, hne, -⟩ := hs.2 e he
      have hadj : (edgeGraph n es).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ := ⟨by simpa using hne, .inl he⟩
      rw [show edgeGraph n es = ⊥ from h] at hadj
      exact hadj
    · rintro rfl
      exact ⟨by simp [SimpleEdgeList], by ext a b; simp [edgeGraph, SimpleGraph.fromRel_adj]⟩

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    (inducedSubgraphWithPropertyPiDec edgeless) :=
  satDec_polyManyOneRed_inducedSubgraphWithPropertyPi _ edgeless_hereditary edgeless_nontrivial
    edgeless_poly

-- The other case of `bot_or_top`: complete graphs have no edgeless graph on two vertices.
example : ¬ ∀ n, (fun _ G => G = ⊤ : GraphProperty) n ⊥ := fun h => by
  have h' : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
  rw [← h 2] at h'
  exact h'

/-! ### Instances for the source graph with one edge -/

-- For edgeless graphs a cell is a root, and the roots for the ends of an edge are adjacent.
private def edgeKit : Rule → Edges
  | .tie => [(0, 0)]
  | _ => []

-- The numbers 0 and 1 are not listed, so they form an edge of the source graph. Both copies of
-- the gadget have the roots 0 and 3.
example : build edgeKit false 1 1 2 2 [] 1 = (8, [(0, 3), (4, 7)], 6) := by decide

example : (build edgeKit true 1 1 2 2 [] 1).2.1.length = 26 := by decide

-- A listed pair is no edge of the source graph.
example : build edgeKit false 1 1 2 2 [(0, 1)] 2 = (8, [], 8) := by decide

-- A clique larger than the graph gives a bound above the number of vertices.
example : ¬ WellFormed (build edgeKit false 1 1 2 2 [] 3) := fun h => absurd h.2.2 (by decide)

-- For triangle-free graphs the arm is one vertex. The cells (0, 1) and (1, 0) of the first copy
-- have the arms 3 and 5, each in a triangle with the roots 0 and 6.
private def triangleKit : Rule → Edges
  | .near | .far => [(1, 0)]
  | .tie => [(0, 0)]
  | .loc => []

example : links triangleKit false 2 2 2 [] 8 = [(0, 3), (0, 5), (0, 6), (3, 6), (5, 6)] := by
  decide

end MetaMathlibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPi
