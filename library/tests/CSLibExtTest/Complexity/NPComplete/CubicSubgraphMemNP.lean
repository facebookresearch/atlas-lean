/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicSubgraphMemNP
import Mathlib.Tactic.FinCases

/-!
# CUBIC SUBGRAPH NP membership tests

The tests decide `K₄`, which is cubic; `K₄` with a pendant edge and an isolated vertex, whose cubic
subgraph is a proper subgraph; the triangle, which has no cubic subgraph; a malformed instance
listing an edge in both orientations; and an undecodable bit string. They then extract the verifier
that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.CubicSubgraphMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CubicSubgraph

-- The complete graph on four vertices.
private abbrev k4 : CubicSubgraphInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

private theorem k4_accepted : cubicSubgraphDec (bitEncode k4) = true := by
  classical
  simp only [cubicSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, Graph k4, le_rfl, ⟨s(0, 1), ?_⟩, fun v => Or.inr ?_⟩
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have h : (Graph k4).neighborFinset v = Finset.univ.erase v := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
        Finset.mem_erase, Finset.mem_univ, and_true]
      fin_cases v <;> fin_cases w <;> decide
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    rfl

-- `K₄` on the vertices `0, 1, 2, 3`, with a pendant edge `(3, 4)` and an isolated vertex `5`: the
-- cubic subgraph is `K₄`, in which the vertices `4` and `5` have degree `0`.
private abbrev pendant : CubicSubgraphInstance :=
  (6, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4)])

private theorem pendant_accepted : cubicSubgraphDec (bitEncode pendant) = true := by
  classical
  simp only [cubicSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq]
  let H : SimpleGraph (Fin 6) := Cslib.Complexity.Karp.edgeGraph 6 k4.2
  have hH : ∀ v, H.neighborFinset v =
      if v.val < 4 then Finset.univ.filter fun w : Fin 6 => w.val < 4 ∧ w ≠ v else ∅ := by
    intro v
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [H, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases v <;> fin_cases w <;> decide
  refine ⟨by unfold WellFormed; decide, H, fun u v huv => ?_, ⟨s(0, 1), ?_⟩, fun v => ?_⟩
  · simp only [H, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at huv ⊢
    refine ⟨huv.1, ?_⟩
    rcases huv.2 with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · exact Or.inr (List.mem_append_left _ h)
  · simp [H, Cslib.Complexity.Karp.edgeGraph]
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, hH]
    fin_cases v <;> decide

-- The triangle: a subgraph with an edge has a vertex of degree `1` or `2`, never `3`.
private abbrev triangle : CubicSubgraphInstance := (3, [(0, 1), (1, 2), (2, 0)])

private theorem triangle_rejected : cubicSubgraphDec (bitEncode triangle) = false := by
  classical
  simp only [cubicSubgraphDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, H, -, ⟨e, he⟩, hdeg⟩
  induction e using Sym2.ind with
  | mk u v =>
    have hpos : 0 < H.degree u := (H.degree_pos_iff_exists_adj u).mpr ⟨v, he⟩
    have hlt := H.degree_lt_card_verts u
    simp only [Fintype.card_fin] at hlt
    rcases hdeg u with h | h <;> omega

-- `K₄` with the edge `{0, 1}` listed in both orientations is malformed.
private abbrev twice : CubicSubgraphInstance :=
  (4, [(0, 1), (1, 0), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

private theorem twice_rejected : cubicSubgraphDec (bitEncode twice) = false := by
  classical
  simp only [cubicSubgraphDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  revert hw
  unfold WellFormed
  decide

example : cubicSubgraphDec [true] = false := by
  have hd : bitDecode (α := CubicSubgraphInstance) [true] = none := rfl
  simp [cubicSubgraphDec, hd]

-- The verifier accepts a short certificate for each yes-instance and rejects every short
-- certificate for the no-instances.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode k4).length ∧ R (bitEncode k4, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode pendant).length ∧
      R (bitEncode pendant, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length →
      R (bitEncode triangle, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode twice).length →
      R (bitEncode twice, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := cubicSubgraph_mem_NP
  have hrej : ∀ x, cubicSubgraphDec x = false →
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
    intro x hx w hw
    cases hr : R (x, w) with
    | false => rfl
    | true =>
      have ha := (h x).mpr ⟨w, hw, hr⟩
      rw [hx] at ha
      contradiction
  exact ⟨p, R, hR, (h _).mp k4_accepted, (h _).mp pendant_accepted,
    hrej _ triangle_rejected, hrej _ twice_rejected⟩

end CSLibExtTest.Complexity.NPComplete.CubicSubgraphMemNP
