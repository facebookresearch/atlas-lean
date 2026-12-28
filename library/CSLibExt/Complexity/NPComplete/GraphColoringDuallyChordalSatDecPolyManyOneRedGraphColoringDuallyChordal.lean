/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoringDuallyChordalDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphSatDecPolyManyOneRedMinimumKConnectedSubgraph
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Logic.Equiv.Fin.Basic
-- Unfold the two public ordering predicates to exhibit the identity ordering.
import all CSLibExt.Complexity.NPComplete.DuallyChordalDefs

/-!
# SAT reduces to GRAPH K-COLORABILITY on dually chordal graphs

Use the SAT-to-3-COLOR map and the edge gadgets of `GraphColoring.Hardness` to obtain a simple
edge list. Add one vertex adjacent to every old vertex, using `MinimumKConnectedSubgraph.spokes`.
This last vertex is a maximum neighbour throughout the identity ordering, and it needs one new
color. Thus the reduction always asks for four colors.

A binary vertex count alone would not give a polynomial bound on the number of spokes. We keep
the unary 3-COLOR encoding as well: every loop-free edge takes at least three bits, enough for
the three new vertices of its gadget. This also works for malformed SAT inputs, which `reduceCol`
maps to the complete graph on four vertices.

## References

- [M. R. Garey and D. S. Johnson, *Computers and Intractability* (problem GT4)][garey1979computers]
  (not read; unverified).
- [A. Leitert, *3-Colourability of dually chordal graphs in linear time*
  (Theorem 1)][leitert2012colourability] (not read; unverified).
- [A. Brandstädt, V. D. Chepoi and F. F. Dragan, *The algorithmic use of hypertree structure and
  maximum neighbourhood orderings*][brandstadt1998algorithmic] (not read; unverified).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_185`, problem
  Colourability, note `ref_1504` (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringDuallyChordal

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding
open GraphColoring (GraphColoringInstance)
open GraphColoring.Hardness
open MinimumKConnectedSubgraph (spokes cone_edge_conditions)

private def withApex (n : ℕ) (es : List (ℕ × ℕ)) : GraphColoringInstance :=
  (n + 1, spokes n ++ es, 4)

private theorem adj_last {n : ℕ} {es : List (ℕ × ℕ)} {v : Fin (n + 1)} (hv : v ≠ Fin.last n) :
    (edgeGraph (n + 1) (spokes n ++ es)).Adj v (Fin.last n) := by
  refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hv, .inl (List.mem_append_left _ ?_)⟩
  exact List.mem_map.mpr ⟨v.val, List.mem_range.mpr (Fin.val_lt_last hv), rfl⟩

private theorem wellFormed_withApex {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n) (he : es ≠ [])
    (hs : GraphColoring.WellFormed (n, es, 3)) : WellFormed (withApex n es) := by
  have hpos : 0 < n := by omega
  -- The cone has the same simple-edge-list condition. Nonemptiness supplies its budget bound.
  have hw := (cone_edge_conditions (es := es) hpos).mpr ⟨⟨hpos, hs⟩, .inr he⟩
  refine ⟨hw.1, ⟨Nat.succ_pos 3, Nat.succ_le_succ hn⟩, Equiv.refl _, fun i =>
    ⟨Fin.last n, Fin.le_last i, ?_, fun _ _ _ l _ _ => ?_⟩⟩
  · exact or_iff_not_imp_left.mpr fun h => adj_last (es := es) (Ne.symm h)
  · exact or_iff_not_imp_left.mpr fun h => (adj_last (es := es) h).symm

-- Delete the apex color from the palette, or extend a coloring with a fresh last color.
private theorem colorable_withApex_iff {n k : ℕ} {es : List (ℕ × ℕ)} :
    (edgeGraph (n + 1) (spokes n ++ es)).Colorable (k + 1) ↔ (edgeGraph n es).Colorable k := by
  have old (u v : Fin n) : (edgeGraph (n + 1) (spokes n ++ es)).Adj u.castSucc v.castSucc ↔
      (edgeGraph n es).Adj u v := by
    simp [edgeGraph, SimpleGraph.fromRel_adj, spokes, u.isLt.ne', v.isLt.ne']
  constructor
  · rintro ⟨c⟩
    let e := (finSuccAboveEquiv (c (Fin.last n))).symm
    refine ⟨SimpleGraph.Coloring.mk (fun u =>
      e ⟨c u.castSucc, c.valid (adj_last (Fin.castSucc_ne_last u))⟩) ?_⟩
    exact fun {u v} h he => c.valid ((old u v).mpr h) (congrArg Subtype.val (e.injective he))
  · rintro ⟨c⟩
    refine ⟨SimpleGraph.Coloring.mk (Fin.lastCases (Fin.last k) (fun u => (c u).castSucc)) ?_⟩
    intro u v h
    cases u using Fin.lastCases <;> cases v using Fin.lastCases <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    · exact (h.ne rfl).elim
    · exact (Fin.castSucc_ne_last _).symm
    · exact Fin.castSucc_ne_last _
    · exact fun he => c.valid ((old _ _).mp h) (Fin.castSucc_inj.mp he)

private theorem correct {n : ℕ} {es : List (ℕ × ℕ)} (he : es ≠ [])
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = graphColoringDuallyChordalDec
      (bitEncode (withApex (n + 3 * es.length) (gad n es))) := by
  have hs := wellFormed_target (n := n) (es := es) fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have hn : 3 ≤ n + 3 * es.length := by
    have := List.length_pos_iff.mpr he
    omega
  have hg : gad n es ≠ [] := by
    cases es with
    | nil => contradiction
    | cons e es => simp [gad, gadget]
  have hw := wellFormed_withApex hn hg hs
  rw [← graphColoringDec_target hb, Bool.eq_iff_iff]
  simp only [GraphColoring.graphColoringDec, graphColoringDuallyChordalDec, bitDecode_bitEncode,
    decide_eq_true_eq, hs, hw, true_and]
  exact (colorable_withApex_iff (n := n + 3 * es.length) (es := gad n es) (k := 3)).symm

-- The unary input bounds the vertex count of the simple graph even after replacing its edges.
private theorem target_le_length {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 ≠ e.2) : (target n es).1 ≤ (encodeE n es).length := by
  have h : 3 * es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      have hne := hb e List.mem_cons_self
      have htail := ih fun a ha => hb a (List.mem_cons_of_mem _ ha)
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil] at htail ⊢
      omega
  simp only [target, encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
  omega

-- Cap the loop even on arbitrary pairs, where the binary count could be exponentially large.
private theorem polyWithApex : PolyRaw (fun p : List Bool × GraphColoringInstance =>
    withApex (p.1.take p.2.1).length p.2.2.1) := by
  unfold withApex spokes
  fun_prop

open GraphColoring.Transducer (convF isPolyTime_convF)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

/-- **SAT reduces to GRAPH K-COLORABILITY on dually chordal graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: generalising Leitert (2012), Theorem 1, which states it for
$K = 4$ colours (4-COLOURABILITY is NP-complete for dually chordal graphs); the source is a
preprint; no published version is listed. Leitert credits the idea of the reduction (adding a
universal vertex) to Brandstädt, Chepoi and Dragan (1998). Per ISGCI, class gc_185, COLOURABILITY is
NP-complete (citing a personal communication from Vinicius Santos, note ref_1504). -/
public theorem satDec_polyManyOneRed_graphColoringDuallyChordal :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphColoringDuallyChordalDec := by
  obtain ⟨F, hF, hFe⟩ := polyWithApex
  refine ⟨F ∘ (fun y => delimit (bitEncode y) ++ convF y) ∘ reduceCol,
    (isPolyTime_reduceCol.comp (polyPack polyEncode isPolyTime_convF)).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  -- The palette edge survives in both branches, including the fallback for malformed inputs.
  have hm : (0, 1) ∈ es := by
    unfold reduceCol at hx
    split at hx
    · rename_i φ _
      unfold toCol at hx
      rw [← (encodeE_inj hx).2]
      exact List.mem_reverse.mpr (colGood_colSt φ).palette.1
    · unfold noCol at hx
      rw [← (encodeE_inj hx).2]
      exact List.mem_cons_self
  have hlen := target_le_length (n := n) (es := es) fun e h => (hb e h).2.2
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE,
    ← PolyRaw.encode_pair, hFe]
  simp only [List.length_take_of_le hlen]
  exact correct (List.ne_nil_of_mem hm) hb

end MetaMathlibExt.Complexity.NPComplete.GraphColoringDuallyChordal
