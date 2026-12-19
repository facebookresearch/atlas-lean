/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityP4BipartiteDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SAT reduces to 3-colorability of P₄-bipartite graphs

`satDec_polyManyOneRed_threeColorabilityP4Bipartite` uses the edge gadgets of the graph
coloring reduction. The original vertices are independent and the fresh vertices split
into triangles with no edges between different triangles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityP4Bipartite

open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)
open GraphColoring.Hardness GraphColoring.Transducer
open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding

section Helpers

open Cslib.Complexity.PolynomialEncoding.StreamScan

private def dropBound (x : List Bool) : List Bool :=
  delimit (field true false x) ++ field true false (field false true x)

private theorem poly_dropBound : IsPolyTime dropBound :=
  polyAppend ((polyField true false).comp polyDelimit)
    ((polyField false true).comp (polyField true false))

private theorem dropBound_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    dropBound (bitEncode ((n, es, 3) : GraphColoringInstance)) = bitEncode (n, es) := by
  change dropBound (delimit (bitEncode n) ++ (delimit (bitEncode es) ++ bitEncode (3 : ℕ))) =
    delimit (bitEncode n) ++ bitEncode es
  simp [dropBound, field_delimit]

-- Every edge on fresh vertices stays within one block of three consecutive labels.
private theorem sameBlock {n : ℕ} (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (k x y : ℕ) (hx : n ≤ x) (hy : n ≤ y)
    (he : (x, y) ∈ gad (n + 3 * k) es) : (x - n) / 3 = (y - n) / 3 := by
  induction es generalizing k with
  | nil => simp [gad] at he
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    obtain ⟨hu, hv⟩ := hb (u, v) (by simp)
    simp only [gad, List.mem_append] at he
    rcases he with he | he
    · simp only [gadget, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
      omega
    · apply ih (fun e h => hb e (List.mem_cons_of_mem _ h)) (k + 1)
      rwa [show n + 3 * (k + 1) = n + 3 * k + 3 by omega]

private theorem partition_target {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : IsP4Bipartite (Graph (target n es)) := by
  let A : Set (Fin (n + 3 * es.length)) := {v | v.val < n}
  have h01 : (SimpleGraph.pathGraph 4).Adj 0 1 := by rw [SimpleGraph.pathGraph_adj]; decide
  refine ⟨A, ?_, ?_⟩
  · rintro ⟨f⟩
    have h : (edgeGraph _ (gad n es)).Adj (f 0).val (f 1).val := f.map_rel_iff.mpr h01
    have h0 : (f 0).val.val < n := (f 0).property
    have h1 : (f 1).val.val < n := (f 1).property
    have big := (gad_good n es n le_rfl hb).2
    rw [edgeGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h <;> have := (big _ h).1 <;> omega
  · rintro ⟨f⟩
    let v (i : Fin 4) := (f i).val.val
    have fresh (i : Fin 4) : n ≤ v i := Nat.le_of_not_lt (f i).property
    have block (i j : Fin 4) (h : (SimpleGraph.pathGraph 4).Adj i j) :
        (v i - n) / 3 = (v j - n) / 3 := by
      have ha : (edgeGraph _ (gad n es)).Adj (f i).val (f j).val := f.map_rel_iff.mpr h
      rw [edgeGraph, SimpleGraph.fromRel_adj] at ha
      rcases ha.2 with he | he
      · exact sameBlock es hb 0 _ _ (fresh i) (fresh j) he
      · exact (sameBlock es hb 0 _ _ (fresh j) (fresh i) he).symm
    have b1 := block 0 1 h01
    have b2 := block 1 2 (by rw [SimpleGraph.pathGraph_adj]; decide)
    have b3 := block 2 3 (by rw [SimpleGraph.pathGraph_adj]; decide)
    have allBlocks (i : Fin 4) : (v i - n) / 3 = (v 0 - n) / 3 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
    let g (i : Fin 4) : Fin 3 := ⟨(v i - n) % 3, Nat.mod_lt _ (by decide)⟩
    have inj : Function.Injective g := by
      intro i j hij
      have hm : (v i - n) % 3 = (v j - n) % 3 := congrArg Fin.val hij
      apply f.injective
      apply Subtype.ext
      apply Fin.ext
      change v i = v j
      have := (allBlocks i).trans (allBlocks j).symm
      have hi := fresh i
      have hj := fresh j
      omega
    simpa using Fintype.card_le_of_injective g inj

private theorem decision_target {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    threeColorabilityP4BipartiteDec (dropBound (bitEncode (target n es))) =
      col3Dec (encodeE n es) := by
  rw [← graphColoringDec_target hb]
  have hp := partition_target (n := n) (es := es) (fun e h => ⟨(hb e h).1, (hb e h).2.1⟩)
  apply Bool.eq_iff_iff.mpr
  unfold target at *
  simp only [dropBound_encode, threeColorabilityP4BipartiteDec, GraphColoring.graphColoringDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  change (GraphColoring.WellFormed (target n es) ∧ IsP4Bipartite (Graph (target n es))) ∧
    GraphColoringFeasible (target n es) ↔ GraphColoring.WellFormed (target n es) ∧
      GraphColoringFeasible (target n es)
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hp⟩, h.2⟩⟩

end Helpers

/-- **SAT reduces to 3-COLORABILITY OF P_4-BIPARTITE GRAPHS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Barbato and Bezzi (2021), via monopolar graphs; Garey and
Johnson (1979), [GT4] (parent problem); ISGCI, class "`P_4`-bipartite". -/
public theorem satDec_polyManyOneRed_threeColorabilityP4Bipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorabilityP4BipartiteDec
    := by
  refine ⟨dropBound ∘ convF ∘ reduceCol,
    (isPolyTime_reduceCol.comp isPolyTime_convF).comp poly_dropBound, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply]
  obtain ⟨n, es, h, hb⟩ := reduceCol_range x
  rw [h, convF_encodeE]
  exact (decision_target hb).symm

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityP4Bipartite
