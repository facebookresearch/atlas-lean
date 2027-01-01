/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetLocallyConnectedDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphSatDecPolyManyOneRedMinimumKConnectedSubgraph
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.UnaryGraph
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# SAT reduces to INDEPENDENT SET on locally connected graphs

An instance asks for at least `k` pairwise nonadjacent vertices in a simple graph on `n`
vertices, with `0 < k ≤ n` and every open neighbourhood inducing a connected graph.

Starting from Karp's INDEPENDENT SET, add two adjacent universal vertices. Every open
neighbourhood now contains a universal vertex. In the complement this construction just
adds isolated vertices, so it preserves the existence of a `k`-clique for nonempty input
graphs. A zero bound maps to a single edge with bound one, even for the empty graph.

The header extraction is adapted from `CSLibExt.Complexity.NPComplete.BiclusterEditingHardness`.
We use `Karp.UnaryGraph` to read the old edges and the unary vertex count, which bounds the
loops writing `MinimumKConnectedSubgraph.spokes` for the two new vertices. The empty output
of `cliqueToDensest` detects malformed input before any bound test. An oversized bound also
maps to the empty bit string, a no-instance.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory
of NP-Completeness*, W. H. Freeman (1979), problem [GT20] (not read; unverified).
ISGCI, *Information System on Graph Classes and their Inclusions*, class gc_932, Independent
set, reference [1506], communication by P. Irzhavski (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetLocallyConnected

open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)
open MinimumKConnectedSubgraph (spokes)
open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp UnaryGraph
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

local notation "Bits" => List Bool
local notation "Edges" => List (ℕ × ℕ)

private abbrev target (n k : ℕ) (es : Edges) : TriangleFreeIndependentSetInstance :=
  (n + 2, spokes (n + 1) ++ (spokes n ++ es), k)

variable {n k : ℕ} {bs : Bits}

private theorem mem_target {u v : ℕ} {es : Edges} :
    (u, v) ∈ (target n k es).2.1 ↔ (n ≤ v ∧ v < n + 2 ∧ u < v) ∨ (u, v) ∈ es := by
  simp only [spokes, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq, ← or_assoc]
  apply or_congr _ Iff.rfl
  simp only [← and_assoc, exists_and_right, exists_eq_right]
  omega

private theorem target_nodup (n k : ℕ) (bs : Bits) :
    (target n k (edgesOfBits n bs)).2.1.Nodup := by
  have hd (m : ℕ) : (spokes m).Nodup :=
    List.nodup_range.map (fun _ _ h => congrArg Prod.fst h)
  have sep (m : ℕ) (es : Edges) (h : ∀ e ∈ es, e.2 < m) :
      ∀ a ∈ spokes m, ∀ b ∈ es, a ≠ b := by
    rintro a ha _ hb rfl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact (h _ hb).ne rfl
  refine List.nodup_append.mpr ⟨hd _, List.nodup_append.mpr ⟨hd _,
    (pairs_nodup n).sublist (edges_sublist n bs), sep _ _ fun _ he => (edge_increasing he).2⟩,
    sep _ _ ?_⟩
  intro e he
  rcases List.mem_append.mp he with h | h
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact Nat.lt_succ_self n
  · exact Nat.lt_succ_of_lt (edge_increasing h).2

private theorem universal {es : Edges} {u : Fin (n + 2)} (hu : n ≤ u.val) :
    (Graph (target n k es)).IsUniversal u := by
  intro v hne
  refine ⟨hne, ?_⟩
  change (u.val, v.val) ∈ (target n k es).2.1 ∨ (v.val, u.val) ∈ (target n k es).2.1
  rw [mem_target, mem_target]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact .inl (.inl ⟨hu.trans h.le, v.isLt, h⟩)
  · exact .inr (.inl ⟨hu, u.isLt, h⟩)

private theorem wellFormed_target (bs : Bits) (hk : 0 < k) (hle : k ≤ n + 2) :
    WellFormed (target n k (edgesOfBits n bs)) := by
  refine ⟨⟨target_nodup n k bs, ?_⟩, hk, hle, ?_⟩
  · have inc {u v : ℕ} (he : (u, v) ∈ (target n k (edgesOfBits n bs)).2.1) :
        u < v ∧ v < n + 2 := by
      rcases mem_target.mp he with ⟨_, hv, huv⟩ | h
      · exact ⟨huv, hv⟩
      · exact ⟨(edge_increasing h).1, (edge_increasing h).2.trans_le (Nat.le_add_right _ _)⟩
    rintro ⟨u, v⟩ he
    obtain ⟨huv, hv⟩ := inc he
    exact ⟨huv.trans hv, hv, huv.ne, fun h => huv.not_gt (inc h).1⟩
  · intro v
    let G := Graph (target n k (edgesOfBits n bs))
    change Fin (n + 2) at v
    obtain ⟨u, hu, hne⟩ : ∃ u : Fin (n + 2), n ≤ u.val ∧ u ≠ v := by
      by_cases h : n = v.val
      · exact ⟨⟨n + 1, by omega⟩, Nat.le_succ _, Fin.ne_of_val_ne (by simp [h])⟩
      · exact ⟨⟨n, by omega⟩, le_rfl, Fin.ne_of_val_ne h⟩
    have h : G.IsUniversal u := universal hu
    let r : G.neighborSet v := ⟨u, (h hne).symm⟩
    apply SimpleGraph.Connected.of_isUniversal (v := r)
    intro w hw
    exact SimpleGraph.induce_adj.mpr (h fun he => hw (Subtype.ext he))

-- In the complement the two new vertices are isolated, and the old graph is unchanged.
private theorem compl_target (hb : bs.length = (pairs n).length) (k : ℕ) :
    (Graph (target n k (edgesOfBits n bs)))ᶜ = (toGraph n bs)ᶜ.map (Fin.castAddEmb 2) := by
  let G := Graph (target n k (edgesOfBits n bs))
  have listed (i j : Fin n) : (i.val, j.val) ∈ (target n k (edgesOfBits n bs)).2.1 ↔
      i.val < j.val ∧ adjBits n bs i j = true := by
    rw [mem_target, or_iff_right (fun h => j.isLt.not_ge h.1)]
    exact ⟨fun h => ⟨(edge_increasing h).1, (mem_edges hb (edge_increasing h).1 j.isLt).mp h⟩,
      fun h => (mem_edges hb h.1 j.isLt).mpr h.2⟩
  have old (i j : Fin n) : Gᶜ.Adj (Fin.castAdd 2 i) (Fin.castAdd 2 j) ↔
      (toGraph n bs)ᶜ.Adj i j := by
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj]
    have ne : Fin.castAdd 2 i ≠ Fin.castAdd 2 j ↔ i ≠ j := by simp
    rw [ne]
    refine and_congr_right fun hij => not_congr ?_
    change (Fin.castAdd 2 i ≠ Fin.castAdd 2 j ∧
      ((i.val, j.val) ∈ (target n k (edgesOfBits n bs)).2.1 ∨
       (j.val, i.val) ∈ (target n k (edgesOfBits n bs)).2.1)) ↔
        (i ≠ j ∧ adjBits n bs i j = true)
    rw [ne, listed, listed, adjBits_comm n bs j i, ← or_and_right,
      and_iff_right (lt_or_gt_of_ne (Fin.val_ne_of_ne hij))]
  ext u v
  rw [SimpleGraph.map_adj]
  constructor
  · intro h
    obtain ⟨hne, hn⟩ := (SimpleGraph.compl_adj G u v).mp h
    have hu : u.val < n := lt_of_not_ge fun hu => hn (universal hu hne)
    have hv : v.val < n := lt_of_not_ge fun hv => hn (universal hv hne.symm).symm
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, (old _ _).mp h, rfl, rfl⟩
  · rintro ⟨i, j, h, rfl, rfl⟩
    exact (old i j).mpr h

private theorem feasible_target (hb : bs.length = (pairs n).length) (hn : 0 < n) (k : ℕ) :
    TriangleFreeIndependentSetFeasible (target n k (edgesOfBits n bs)) ↔
      ∃ s, (toGraph n bs).IsNIndepSet k s := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have same : (∃ s, (Graph (target n k (edgesOfBits n bs))).IsNIndepSet k s) ↔
      ∃ s, (toGraph n bs).IsNIndepSet k s := by
    rw [← not_iff_not, not_exists, not_exists]
    change (Graph (target n k (edgesOfBits n bs))).IndepSetFree k ↔ (toGraph n bs).IndepSetFree k
    rw [← SimpleGraph.cliqueFree_compl, ← SimpleGraph.cliqueFree_compl, compl_target hb,
      SimpleGraph.cliqueFree_map_iff]
  rw [← same]
  constructor
  · rintro ⟨s, hs, hi⟩
    obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq hs
    exact ⟨t, hi.mono (Finset.coe_subset.mpr ht), hcard⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, hs.card_eq.ge, hs.isIndepSet⟩

/-! ## From unary Karp headers to the binary edge-list encoding -/

private theorem polySpokes {m : Bits → ℕ} (hm : Unary m) :
    IsPolyTime fun x => bitEncode (spokes (m x)) := by
  simp only [spokes, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    List.flatMap_map]
  exact polyRange hm (f := fun x i => delimit (bitEncode (i, m x)))
    ((polyPack (Unary.length polyFirstFrame).binary hm.lift.binary).comp polyDelimit)

private def convertGraph (x : Bits) : Bits :=
  let k := (firstFrame (header x)).length
  let n := (firstFrame (header (afterFrame (header x)))).length
  if (cliqueToDensest x).isEmpty then []
  else if decide (k ≤ n) then
    if decide (k ≠ 0) then bitEncode (target n k (sourceEdges x))
    else bitEncode (target 0 1 [])
  else []

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hh : IsPolyTime header := polyScan _ _ _
  have hk := Unary.length (hh.comp polyFirstFrame)
  have hn := Unary.length (((hh.comp polyAfterFrame).comp hh).comp polyFirstFrame)
  have he := polyAppend (polySpokes (hn.add (Unary.const 1)))
    (polyAppend (polySpokes hn) polySourceEdges)
  unfold convertGraph
  refine polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [])
    (polyIte (hk.le hn) (polyIte (hk.ne (Unary.const 0)) ?_ (polyConst _)) (polyConst []))
  simp only [target, PolyRaw.encode_pair, PolyRaw.encode_append]
  exact polyPack (hn.add (Unary.const 2)).binary (polyPack he hk.binary)

private theorem zero_bound :
    independentSetLocallyConnectedDec (bitEncode (target 0 1 [])) = true := by
  simp only [independentSetLocallyConnectedDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨wellFormed_target (n := 0) (k := 1) [] (by decide) (by decide), {0}, by simp [target], ?_⟩
  simp [SimpleGraph.isIndepSet_iff]

private theorem convert_correct (x : Bits) :
    indSetDec x = independentSetLocallyConnectedDec (convertGraph x) := by
  have bad : independentSetLocallyConnectedDec [] = false := rfl
  cases hx : decodeKG x with
  | none => simp [convertGraph, cliqueToDensest, hx, indSetDec, kgDec_of_decodeKG_eq_none hx, bad]
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    obtain rfl := decodeKG_eq_some_iff.mp hx
    rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · have valid : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
        simp only [cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte, PolyRaw.encode_pair]
        cases bitEncode n <;> rfl
      simp only [convertGraph, valid, Bool.false_eq_true, ↓reduceIte, sourceEdges,
        decodeKG_encodeKG, hb, true_and, decide_eq_true_eq]
      simp only [encodeKG, header_unary, firstFrame_delimit, afterFrame_delimit,
        List.length_replicate]
      by_cases hle : k ≤ n
      · rw [ite_eq_left hle]
        by_cases hk : k ≠ 0
        · rw [ite_eq_left hk]
          have hw := wellFormed_target (n := n) (k := k) bits (by omega) (by omega)
          simp only [independentSetLocallyConnectedDec, bitDecode_bitEncode, decide_eq_true_eq,
            hw, true_and, feasible_target hb (by omega)]
        · rw [ite_eq_right hk, zero_bound, eq_self, iff_true]
          exact ⟨∅, by simp [SimpleGraph.isNIndepSet_iff, SimpleGraph.isIndepSet_iff,
            not_ne_iff.mp hk]⟩
      · rw [ite_eq_right hle, bad, Bool.false_eq_true, iff_false]
        rintro ⟨s, hs⟩
        exact hle (by simpa [hs.card_eq] using Finset.card_le_univ s)
    · simp [convertGraph, cliqueToDensest, hb, bad]

/-- **SAT reduces to INDEPENDENT SET on locally connected graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: per ISGCI (graphclasses.org, class gc_932, locally
connected), Independent set is NP-complete, citing its reference [1506], a communication by P.
Irzhavski: adding a universal vertex to a connected graph gives a locally connected graph,
"Similarly for independent set". -/
public theorem satDec_polyManyOneRed_independentSetLocallyConnected :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentSetLocallyConnectedDec := by
  exact (satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    ⟨convertGraph, polyConvertGraph, convert_correct⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetLocallyConnected
