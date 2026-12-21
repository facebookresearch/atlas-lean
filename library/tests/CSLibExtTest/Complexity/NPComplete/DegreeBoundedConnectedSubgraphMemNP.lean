/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphMemNP
import Mathlib.Tactic.FinCases

/-!
# DEGREE-BOUNDED CONNECTED SUBGRAPH NP membership tests

The tests decide the graph with the single edge `0 — 1` and edge bound `1`, with degree bound `1`
(accepted) and `0` (rejected), and extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.DegreeBoundedConnectedSubgraphMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraph
open Cslib.Complexity.Karp (edgeGraph)

-- The single edge `0 — 1` on two vertices, degree bound `d`, edge bound `1`.
private abbrev edge (d : ℕ) : DegreeBoundedConnectedSubgraphInstance := (2, [(0, 1)], d, 1)

private theorem edge_wellFormed (d : ℕ) (hd : d ≤ 2) : WellFormed (edge d) :=
  ⟨by dsimp only; decide, hd, by dsimp only; decide, by dsimp only; decide⟩

private theorem adj_zero_one : (edgeGraph 2 [(0, 1)]).Adj 0 1 := by simp [edgeGraph]

-- With degree bound `1` the edge itself is a connected subgraph.
private theorem edge_accepted :
    degreeBoundedConnectedSubgraphDec (bitEncode (edge 1)) = true := by
  classical
  simp only [degreeBoundedConnectedSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨edge_wellFormed 1 (by decide), [(0, 1)], List.Sublist.refl _, le_rfl, ?_, fun v => ?_⟩
  · have r : ∀ v, (edgeGraph 2 [(0, 1)]).Reachable 0 v := by
      intro v
      fin_cases v
      · exact .refl _
      · exact adj_zero_one.reachable
    exact ⟨fun u v => (r u).symm.trans (r v)⟩
  · rw [← SimpleGraph.card_neighborSet_eq_degree]
    have := Fintype.card_subtype_lt (p := fun x => x ∈ (edgeGraph 2 [(0, 1)]).neighborSet v)
      (x := v) (by simp)
    simp only [Fintype.card_fin] at this
    have e : Fintype.card ((edgeGraph 2 [(0, 1)]).neighborSet v) =
        Fintype.card {x // x ∈ (edgeGraph 2 [(0, 1)]).neighborSet v} :=
      Fintype.card_congr (Equiv.refl _)
    dsimp only
    omega

-- With degree bound `0` it is rejected: the edge bound forces the edge, which gives `0` a
-- neighbor.
private theorem edge_rejected :
    degreeBoundedConnectedSubgraphDec (bitEncode (edge 0)) = false := by
  classical
  simp only [degreeBoundedConnectedSubgraphDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, es, hsub, hlen, -, hdeg⟩
  have : es = [(0, 1)] := hsub.eq_of_length (le_antisymm hsub.length_le hlen)
  subst this
  have h := hdeg 0
  have hpos : 0 < (edgeGraph 2 [(0, 1)]).degree 0 :=
    (SimpleGraph.degree_pos_iff_exists_adj _ _).mpr ⟨1, adj_zero_one⟩
  dsimp only at h
  omega

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (edge 1)).length ∧
      R (bitEncode (edge 1), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (edge 0)).length →
      R (bitEncode (edge 0), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := degreeBoundedConnectedSubgraph_mem_NP
  refine ⟨p, R, hR, (h _).mp edge_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (edge 0), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [edge_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.DegreeBoundedConnectedSubgraphMemNP
