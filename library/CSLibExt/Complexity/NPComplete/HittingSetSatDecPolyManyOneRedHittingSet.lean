/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HittingSetDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to HITTING SET

This module proves `satDec_polyManyOneRed_hittingSet` by converting vertex covers to hitting
sets of edge endpoints. The zero-bound case is decided by whether the edge list is empty.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HittingSet

section Helpers

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private def endpoints (e : ℕ × ℕ) : List ℕ := [e.1, e.2]

private theorem edge_bounds {n : ℕ} {bits : List Bool} {e : ℕ × ℕ}
    (h : e ∈ edgesOfBits n bits) : e.1 < e.2 ∧ e.2 < n := by
  obtain ⟨⟨p, b⟩, hp, hb⟩ := List.mem_filterMap.mp h
  cases b with
  | false => cases hb
  | true =>
    obtain rfl : p = e := Option.some.inj hb
    exact mem_pairs.mp (List.of_mem_zip hp).1

private theorem edge_mem {n u v : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (huv : u < v) (hv : v < n) :
    (u, v) ∈ edgesOfBits n bits ↔ adjBits n bits u v = true := by
  have hkeys : ((pairs n).zip bits).map Prod.fst = pairs n := List.map_fst_zip (by omega)
  have lookup (b : Bool) (he : ((u, v), b) ∈ (pairs n).zip bits) :
      adjBits n bits u v = b := by
    rw [adjBits, min_eq_left huv.le, max_eq_right huv.le,
      KGVerify.lookup_of_mem (by rw [hkeys]; exact pairs_nodup n) he]
    rfl
  constructor
  · intro h
    obtain ⟨⟨p, b⟩, he, hp⟩ := List.mem_filterMap.mp h
    cases b with
    | false => cases hp
    | true =>
      obtain rfl : p = (u, v) := Option.some.inj hp
      exact lookup true he
  · intro h
    have hm : (u, v) ∈ ((pairs n).zip bits).map Prod.fst := by
      rw [hkeys]
      exact mem_pairs.mpr ⟨huv, hv⟩
    obtain ⟨⟨p, b⟩, he, rfl : p = (u, v)⟩ := List.mem_map.mp hm
    obtain rfl : b = true := (lookup b he).symm.trans h
    exact List.mem_filterMap.mpr ⟨((u, v), true), he, rfl⟩

private theorem wellFormed_edges {n k : ℕ} (bits : List Bool) (hk : 0 < k) (hkn : k ≤ n) :
    WellFormed (n, (edgesOfBits n bits).map endpoints, k) := by
  refine ⟨?_, hk, hkn⟩
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  have h := edge_bounds he
  simp only [endpoints, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, and_true]
  exact ⟨⟨h.1.ne, not_false⟩, fun x hx => by rcases hx with rfl | rfl <;> omega⟩

private theorem meets_iff_cover {n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (s : Finset (Fin n)) :
    (∀ c ∈ (edgesOfBits n bits).map endpoints, ∃ x ∈ s, (x : ℕ) ∈ c) ↔
      (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  constructor
  · intro h u v huv
    have hne : u.val ≠ v.val := fun he => huv.1 (Fin.ext he)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨x, hx, hm⟩ := h (endpoints (u.val, v.val))
        (List.mem_map.mpr ⟨_, (edge_mem hb hlt v.isLt).mpr huv.2, rfl⟩)
      simp only [endpoints, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm
      · exact Or.inl (Fin.ext hm ▸ hx)
      · exact Or.inr (Fin.ext hm ▸ hx)
    · obtain ⟨x, hx, hm⟩ := h (endpoints (v.val, u.val))
        (List.mem_map.mpr ⟨_, (edge_mem hb hlt u.isLt).mpr
          (by simpa [adjBits_comm] using huv.2), rfl⟩)
      simp only [endpoints, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm
      · exact Or.inr (Fin.ext hm ▸ hx)
      · exact Or.inl (Fin.ext hm ▸ hx)
  · intro h c hc
    obtain ⟨⟨u, v⟩, he, rfl⟩ := List.mem_map.mp hc
    have hbounds := edge_bounds he
    let a : Fin n := ⟨u, hbounds.1.trans hbounds.2⟩
    let b : Fin n := ⟨v, hbounds.2⟩
    have hab : (toGraph n bits).Adj a b :=
      ⟨fun h => hbounds.1.ne (congrArg Fin.val h),
        (edge_mem hb hbounds.1 hbounds.2).mp he⟩
    rcases h hab with ha | hb
    · exact ⟨a, ha, by simp [endpoints, a]⟩
    · exact ⟨b, hb, by simp [endpoints, b]⟩

private theorem feasible_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    HittingSetFeasible (n, (edgesOfBits n bits).map endpoints, k) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  classical
  constructor
  · rintro ⟨s, hs, hc⟩
    obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs (by simpa using hk)
    exact ⟨t, ht, ((meets_iff_cover hb s).mp hc).subset (by simpa using hst)⟩
  · rintro ⟨s, hs, hc⟩
    exact ⟨s, hs.le, (meets_iff_cover hb s).mpr hc⟩

private theorem zero_cover {n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    (∃ s : Finset (Fin n), s.card = 0 ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      edgesOfBits n bits = [] := by
  rw [← feasible_iff hb (Nat.zero_le n)]
  constructor
  · rintro ⟨s, hs, hc⟩
    change s.card ≤ 0 at hs
    have hzero : s.card = 0 := by omega
    obtain rfl := Finset.card_eq_zero.mp hzero
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨x, hx, _⟩ := hc _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    exact Finset.notMem_empty x hx
  · rintro he
    exact ⟨∅, by simp, by simp [he]⟩

private def pairStep : Option Bool → Bool → Option Bool × List Bool
  | none, b => (none, [true, b])
  | some false, b => (if b then some true else none, [b])
  | some true, b => (some false, [b])

private theorem pairScan (p r : List Bool) :
    scan pairStep (fun _ => [false]) (some false) (delimit p ++ r) =
      delimit p ++ delimit r := by
  have tail (r : List Bool) : scan pairStep (fun _ => [false]) none r = delimit r := by
    induction r with
    | nil => rfl
    | cons b r ih => simp [scan, pairStep, delimit, ih]
  induction p with
  | nil => simp [scan, pairStep, delimit, tail]
  | cons b p ih => simpa [scan, pairStep, delimit] using congrArg (true :: b :: ·) ih

private def edgeMap : List Bool → List Bool := frameMap pairStep (fun _ => [false]) (some false)

private theorem edgeMap_encode (es : List (ℕ × ℕ)) :
    edgeMap (bitEncode es) = bitEncode (es.map endpoints) := by
  change edgeMap ((es.map bitEncode).map delimit).flatten = _
  rw [edgeMap, frameMap_frames]
  change _ = (((es.map endpoints).map bitEncode).map delimit).flatten
  have he (e : ℕ × ℕ) :
      scan pairStep (fun _ => [false]) (some false) (bitEncode e) =
        bitEncode (endpoints e) := by
    change scan pairStep _ _ (delimit (bitEncode e.1) ++ bitEncode e.2) =
      delimit (bitEncode e.1) ++ (delimit (bitEncode e.2) ++ [])
    simpa using pairScan (bitEncode e.1) (bitEncode e.2)
  simp only [List.map_map, Function.comp_def, he]

private def yesBits : List Bool := bitEncode ((1, [], 1) : HittingSetInstance)

private def noBits : List Bool := bitEncode ((1, [[]], 1) : HittingSetInstance)

private theorem yes_dec : hittingSetDec yesBits = true := by
  classical
  simp only [yesBits, hittingSetDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨by simp, by decide, by decide⟩, ∅, by simp, by simp⟩

private theorem no_dec : hittingSetDec noBits = false := by
  classical
  simp only [noBits, hittingSetDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, s, _, hs⟩
  obtain ⟨x, _, hx⟩ := hs [] (by simp)
  simp at hx

private def convertEdges (r : List Bool) : List Bool :=
  if r.isEmpty then [] else
  if decide (Computability.decodeNat (firstFrame r) <
      Computability.decodeNat (firstFrame (afterFrame (afterFrame r)))) then [] else
  if (firstFrame (afterFrame (afterFrame r))).isEmpty then
    if (firstFrame (afterFrame r)).isEmpty then yesBits else noBits
  else delimit (firstFrame r) ++
    (delimit (edgeMap (firstFrame (afterFrame r))) ++ firstFrame (afterFrame (afterFrame r)))

private theorem poly_convertEdges : IsPolyTime convertEdges := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have he := ha.comp hf
  have hk := (ha.comp ha).comp hf
  exact polyIte polyIsEmpty (polyConst []) (polyIte (polyNatLt hf hk) (polyConst [])
    (polyIte (hk.comp polyIsEmpty)
      (polyIte (he.comp polyIsEmpty) (polyConst yesBits) (polyConst noBits))
      (polyPack hf (polyPack (he.comp (polyFrameMap _ _ _)) hk))))

private theorem convert_encode (n k : ℕ) (es : List (ℕ × ℕ)) (t : ℕ) :
    convertEdges (bitEncode (n, es, k, t)) =
      if n < k then [] else if k = 0 then
        if es = [] then yesBits else noBits
      else bitEncode ((n, es.map endpoints, k) : HittingSetInstance) := by
  have hnat (m : ℕ) : (bitEncode m).isEmpty = decide (m = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff, decide_eq_true_eq]
    change Computability.encodeNat m = [] ↔ m = 0
    constructor
    · intro h
      have hd := congrArg Computability.decodeNat h
      rw [Computability.decode_encodeNat] at hd
      exact hd
    · rintro rfl; rfl
  have hframe (p r : List Bool) : (delimit p ++ r).isEmpty = false := by
    cases p <;> rfl
  have hlist (es : List (ℕ × ℕ)) : (bitEncode es).isEmpty = es.isEmpty := by
    cases es with
    | nil => rfl
    | cons e es => exact hframe (bitEncode e) (bitEncode es)
  change convertEdges (delimit (bitEncode n) ++ (delimit (bitEncode es) ++
    (delimit (bitEncode k) ++ bitEncode t))) = _
  simp only [convertEdges, hframe, Bool.false_eq_true, ite_false, firstFrame_delimit,
    afterFrame_delimit, show ∀ m : ℕ, Computability.decodeNat (bitEncode m) = m from
      Computability.decode_encodeNat, hnat, hlist, decide_eq_true_eq, List.isEmpty_iff,
    edgeMap_encode]
  rfl

private theorem nil_dec : hittingSetDec [] = false := rfl

private theorem convert_correct (x : List Bool) :
    vertexCoverDec x = hittingSetDec (convertEdges (cliqueToDensest x)) := by
  classical
  cases hx : decodeKG x with
  | none =>
    rw [show vertexCoverDec x = false from kgDec_of_decodeKG_eq_none hx]
    simp only [cliqueToDensest, hx, convertEdges, List.isEmpty_nil, ite_true, nil_dec]
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    rw [decodeKG_eq_some_iff] at hx
    subst x
    rw [cliqueToDensest, decodeKG_encodeKG]
    apply Bool.eq_iff_iff.mpr
    change kgDec _ _ = true ↔ _
    rw [kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · simp only [hb, true_and, ite_true, convert_encode]
      by_cases hk : n < k
      · simp only [hk, ite_true, nil_dec, Bool.false_eq_true]
        constructor
        · rintro ⟨s, hs, _⟩
          have := Finset.card_le_univ s
          simp only [Fintype.card_fin, hs] at this
          omega
        · simp
      · simp only [hk, ite_false]
        by_cases hz : k = 0
        · subst k
          simp only [ite_true]
          rw [zero_cover hb]
          by_cases he : edgesOfBits n bits = [] <;> simp [he, yes_dec, no_dec]
        · simp only [hz, ite_false, hittingSetDec, bitDecode_bitEncode, decide_eq_true_eq]
          exact (feasible_iff hb (by omega)).symm.trans
            (and_iff_right (wellFormed_edges bits (by omega) (by omega))).symm
    · simp only [hb, ite_false, convertEdges, List.isEmpty_nil, ite_true, nil_dec,
        Bool.false_eq_true, false_and, iff_self]

end Helpers

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction

/-- **SAT reduces to HITTING SET.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SP8]; Karp (1972). -/
public theorem satDec_polyManyOneRed_hittingSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hittingSetDec
    := by
  refine ⟨fun x => convertEdges (cliqueToDensest (isToVc (flipKG (reduceClique x)))),
    (((isPolyTime_reduceClique.comp isPolyTime_flipKG).comp isPolyTime_isToVc).comp
      isPolyTime_cliqueToDensest).comp poly_convertEdges, ?_⟩
  intro x
  rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG,
    indSetDec_eq_vertexCoverDec_isToVc, convert_correct]

end MetaMathlibExt.Complexity.NPComplete.HittingSet
