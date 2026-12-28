/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTreesDefs
import CSLibExt.Computability.Complexity.Karp.PartitionHardness
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Weighted star layouts

The construction for
`satDec_polyManyOneRed_minimumCutLinearArrangementWeightedTrees` uses weighted stars.
Each positive PARTITION entry becomes an edge of twice its weight;
the cut bound is the original total. The cuts immediately beside the center force equal
weight on its two sides. Zero entries are removed, and a zero total uses a one-vertex tree.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

private def crossing (L : List ℕ) (w : ℕ → ℕ) (p : List ℕ) (j : ℕ) : ℕ :=
  ((L.filter fun v => (p.idxOf 0 ≤ j ∧ j < p.idxOf v) ∨
    (p.idxOf v ≤ j ∧ j < p.idxOf 0)).map w).sum

private theorem positions {a b : List ℕ} (hn : (a ++ 0 :: b).Nodup) :
    (a ++ 0 :: b).idxOf 0 = a.length ∧
      (∀ v ∈ a, (a ++ 0 :: b).idxOf v < a.length) ∧
      (∀ v ∈ b, a.length < (a ++ 0 :: b).idxOf v) := by
  obtain ⟨_, hb, hab⟩ := List.nodup_append.mp hn
  have hzero : 0 ∉ a := by
    intro h
    exact hab 0 h 0 (by simp) rfl
  refine ⟨by simp [List.idxOf_append, hzero], ?_, ?_⟩
  · intro v hv
    rw [List.idxOf_append_of_mem hv]
    exact List.idxOf_lt_length_iff.mpr hv
  · intro v hv
    have hva : v ∉ a := fun h => hab v h v (by simp [hv]) rfl
    have hv0 : v ≠ 0 := by
      intro h
      exact (List.nodup_cons.mp hb).1 (h ▸ hv)
    simp only [List.idxOf_append, hva, ite_false, List.idxOf_cons,
      beq_iff_eq, Ne.symm hv0, ite_false]
    omega

private theorem crossing_split (a b : List ℕ) (w : ℕ → ℕ)
    (hn : (a ++ 0 :: b).Nodup) (j : ℕ) :
    crossing (a ++ b) w (a ++ 0 :: b) j ≤
      if j < a.length then (a.map w).sum else (b.map w).sum := by
  obtain ⟨hz, ha, hb⟩ := positions hn
  unfold crossing
  rw [List.filter_append, List.map_append, List.sum_append]
  split
  · rename_i hj
    have he : (b.filter fun v =>
        ((a ++ 0 :: b).idxOf 0 ≤ j ∧ j < (a ++ 0 :: b).idxOf v) ∨
        ((a ++ 0 :: b).idxOf v ≤ j ∧ j < (a ++ 0 :: b).idxOf 0)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v hv
      simp only [decide_eq_true_eq, hz]
      have := hb v hv
      omega
    rw [he, List.map_nil, List.sum_nil, Nat.add_zero]
    exact (List.filter_sublist.map w).sum_le_sum (fun _ _ => Nat.zero_le _)
  · rename_i hj
    have he : (a.filter fun v =>
        ((a ++ 0 :: b).idxOf 0 ≤ j ∧ j < (a ++ 0 :: b).idxOf v) ∨
        ((a ++ 0 :: b).idxOf v ≤ j ∧ j < (a ++ 0 :: b).idxOf 0)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v hv
      simp only [decide_eq_true_eq, hz]
      have := ha v hv
      omega
    rw [he, List.map_nil, List.sum_nil, Nat.zero_add]
    exact (List.filter_sublist.map w).sum_le_sum (fun _ _ => Nat.zero_le _)

private theorem crossing_left (a b : List ℕ) (w : ℕ → ℕ)
    (hn : (a ++ 0 :: b).Nodup) (ha : a ≠ []) :
    crossing (a ++ b) w (a ++ 0 :: b) (a.length - 1) = (a.map w).sum := by
  obtain ⟨hz, hleft, hright⟩ := positions hn
  have hpos : 0 < a.length := List.length_pos_iff.mpr ha
  have h₁ : (a.filter fun v =>
      ((a ++ 0 :: b).idxOf 0 ≤ a.length - 1 ∧
        a.length - 1 < (a ++ 0 :: b).idxOf v) ∨
      ((a ++ 0 :: b).idxOf v ≤ a.length - 1 ∧
        a.length - 1 < (a ++ 0 :: b).idxOf 0)) = a := by
    apply List.filter_eq_self.mpr
    intro v hv
    simp only [decide_eq_true_eq, hz]
    have := hleft v hv
    omega
  have h₂ : (b.filter fun v =>
      ((a ++ 0 :: b).idxOf 0 ≤ a.length - 1 ∧
        a.length - 1 < (a ++ 0 :: b).idxOf v) ∨
      ((a ++ 0 :: b).idxOf v ≤ a.length - 1 ∧
        a.length - 1 < (a ++ 0 :: b).idxOf 0)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv
    simp only [decide_eq_true_eq, hz]
    have := hright v hv
    omega
  simp only [crossing, List.filter_append, h₁, h₂, List.append_nil]

private theorem crossing_right (a b : List ℕ) (w : ℕ → ℕ)
    (hn : (a ++ 0 :: b).Nodup) :
    crossing (a ++ b) w (a ++ 0 :: b) a.length = (b.map w).sum := by
  obtain ⟨hz, hleft, hright⟩ := positions hn
  have h₁ : (a.filter fun v =>
      ((a ++ 0 :: b).idxOf 0 ≤ a.length ∧ a.length < (a ++ 0 :: b).idxOf v) ∨
      ((a ++ 0 :: b).idxOf v ≤ a.length ∧ a.length < (a ++ 0 :: b).idxOf 0)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv
    simp only [decide_eq_true_eq, hz]
    have := hleft v hv
    omega
  have h₂ : (b.filter fun v =>
      ((a ++ 0 :: b).idxOf 0 ≤ a.length ∧ a.length < (a ++ 0 :: b).idxOf v) ∨
      ((a ++ 0 :: b).idxOf v ≤ a.length ∧ a.length < (a ++ 0 :: b).idxOf 0)) = b := by
    apply List.filter_eq_self.mpr
    intro v hv
    simp only [decide_eq_true_eq, hz]
    have := hright v hv
    omega
  simp only [crossing, List.filter_append, h₁, h₂, List.nil_append]

private def star (L : List ℕ) (w : ℕ → ℕ) (n K : ℕ) :
    MinimumCutLinearArrangementWeightedTreesInstance :=
  (n, L.map (fun v => ((0, v), w v)), K)

private theorem star_crossing (L : List ℕ) (w : ℕ → ℕ) (n K : ℕ)
    (p : List ℕ) (j : ℕ) :
    (((star L w n K).2.1.filter fun e =>
      (p.idxOf e.1.1 ≤ j ∧ j < p.idxOf e.1.2) ∨
      (p.idxOf e.1.2 ≤ j ∧ j < p.idxOf e.1.1)).map Prod.snd).sum =
        crossing L w p j := by
  simp only [star, List.filter_map, List.map_map, Function.comp_def, crossing]

private theorem star_feasible (L : List ℕ) (w : ℕ → ℕ) (n K : ℕ)
    (hL : (0 :: L).Perm (List.range n)) :
    MinimumCutLinearArrangementWeightedTreesFeasible (star L w n K) ↔
      ∃ a b : List ℕ, (a ++ b).Perm L ∧
        (a.map w).sum ≤ K ∧ (b.map w).sum ≤ K := by
  constructor
  · rintro ⟨p, hp, hcut⟩
    change p.Perm (List.range n) at hp
    have h0 : 0 ∈ p := hp.mem_iff.mpr (hL.mem_iff.mp (by simp))
    obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp h0
    have hn : (a ++ 0 :: b).Nodup := hp.nodup_iff.mpr List.nodup_range
    have hab : (a ++ b).Perm L :=
      ((List.perm_middle.symm.trans hp).trans hL.symm).cons_inv
    have hc (j : ℕ) (hj : j + 1 < n) : crossing (a ++ b) w (a ++ 0 :: b) j ≤ K := by
      change ((List.filter _ (a ++ b)).map w).sum ≤ K
      rw [(hab.filter _).map w |>.sum_eq]
      change crossing L w (a ++ 0 :: b) j ≤ K
      rw [← star_crossing]
      exact hcut j hj
    have hlen := hp.length_eq
    simp only [List.length_append, List.length_cons, List.length_range] at hlen
    refine ⟨a, b, hab, ?_, ?_⟩
    · by_cases ha : a = []
      · simp [ha]
      · rw [← crossing_left a b w hn ha]
        exact hc _ (by have := List.length_pos_iff.mpr ha; omega)
    · by_cases hb : b = []
      · simp [hb]
      · rw [← crossing_right a b w hn]
        exact hc _ (by have := List.length_pos_iff.mpr hb; omega)
  · rintro ⟨a, b, hab, ha, hb⟩
    have hp : (a ++ 0 :: b).Perm (List.range n) :=
      List.perm_middle.trans ((hab.cons 0).trans hL)
    refine ⟨a ++ 0 :: b, hp, ?_⟩
    intro j _
    rw [star_crossing]
    unfold crossing
    rw [← (hab.filter _).map w |>.sum_eq]
    change crossing (a ++ b) w (a ++ 0 :: b) j ≤ K
    apply (crossing_split a b w (hp.nodup_iff.mpr List.nodup_range) j).trans
    split <;> assumption

private theorem star_wellFormed (L : List ℕ) (w : ℕ → ℕ) (n K : ℕ)
    (hL : (0 :: L).Perm (List.range n)) (hw : ∀ v ∈ L, 0 < w v) (hK : 0 < K) :
    WellFormed (star L w n K) := by
  have hn : (0 :: L).Nodup := hL.nodup_iff.mpr List.nodup_range
  obtain ⟨h0, hnodup⟩ := List.nodup_cons.mp hn
  have hmem (v : ℕ) : v ∈ L ↔ v < n ∧ v ≠ 0 := by
    have := hL.mem_iff (a := v)
    simp only [List.mem_cons, List.mem_range] at this
    constructor
    · intro hv
      exact ⟨this.mp (Or.inr hv), fun he => h0 (he ▸ hv)⟩
    · rintro ⟨hv, hv0⟩
      exact (this.mpr hv).resolve_left hv0
  have hn0 : 0 < n := by
    exact List.mem_range.mp (hL.mem_iff.mp (by simp))
  have hg : Graph (star L w n K) = SimpleGraph.starGraph (⟨0, hn0⟩ : Fin n) := by
    change Cslib.Complexity.Karp.edgeGraph n
      ((L.map (fun v => ((0, v), w v))).map Prod.fst) = _
    simp only [List.map_map, Function.comp_def]
    apply SimpleGraph.ext
    funext x y
    apply propext
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      SimpleGraph.starGraph_adj, List.mem_map, Prod.mk.injEq, hmem, Fin.ext_iff]
    constructor
    · rintro ⟨hne, h | h⟩
      · obtain ⟨v, hv, hx, hy⟩ := h
        exact ⟨hne, Or.inl hx.symm⟩
      · obtain ⟨v, hv, hy, hx⟩ := h
        exact ⟨hne, Or.inr hy.symm⟩
    · rintro ⟨hne, hx | hy⟩
      · refine ⟨hne, Or.inl ⟨y.val, ⟨y.isLt, ?_⟩, hx.symm, rfl⟩⟩
        intro he
        exact hne (by omega)
      · refine ⟨hne, Or.inr ⟨x.val, ⟨x.isLt, ?_⟩, hy.symm, rfl⟩⟩
        intro he
        exact hne (by omega)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, hK⟩
  · simpa only [star, List.map_map, Function.comp_def] using
      hnodup.map (fun x y h => Prod.mk.inj h |>.2)
  · intro e he
    simp only [star, List.map_map, Function.comp_def] at he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    obtain ⟨hvn, hv0⟩ := (hmem v).mp hv
    refine ⟨hn0, hvn, hv0.symm, ?_⟩
    simp only [star, List.map_map, Function.comp_def, List.mem_map, Prod.mk.injEq]
    rintro ⟨u, _, he, _⟩
    exact hv0 he.symm
  · rw [hg]
    exact SimpleGraph.isTree_starGraph _
  · intro e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    exact hw v hv

private theorem selection_iff (L : List ℕ) (w : ℕ → ℕ) (K : ℕ)
    (ht : (L.map w).sum = K * 2) :
    (∃ a b : List ℕ, (a ++ b).Perm L ∧
      (a.map w).sum ≤ K ∧ (b.map w).sum ≤ K) ↔
    ∃ s : List ℕ, s.Sublist (L.map w) ∧ s.sum = K := by
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    have he := (hab.map w).sum_eq
    simp only [List.map_append, List.sum_append, ht] at he
    obtain ⟨s, hs, hsub⟩ := List.exists_perm_sublist
      ((List.sublist_append_left a b).map w) (hab.map w)
    exact ⟨s, hsub, hs.sum_eq.trans (by omega)⟩
  · rintro ⟨s, hs, he⟩
    obtain ⟨a, ha, rfl⟩ := List.sublist_map_iff.mp hs
    obtain ⟨b, hab⟩ := ha.exists_perm_append
    have hsum := (hab.map w).sum_eq
    simp only [List.map_append, List.sum_append, ht, he] at hsum
    exact ⟨a, b, hab.symm, he.le, by omega⟩

private def leaves (xs : List ℕ) : List ℕ := (List.range xs.length).map Nat.succ

private def weight (xs : List ℕ) (v : ℕ) : ℕ := xs.getD (v - 1) 0

private theorem leaves_range (xs : List ℕ) :
    (0 :: leaves xs).Perm (List.range (xs.length + 1)) := by
  rw [List.range_succ_eq_map]
  exact List.Perm.refl _

private theorem leaves_weights (xs : List ℕ) : (leaves xs).map (weight xs) = xs := by
  unfold leaves weight
  simp only [List.map_map, Function.comp_def, Nat.succ_sub_one]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simpa only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, List.getD_cons_zero, List.getD_cons_succ] using congrArg (a :: ·) ih

private theorem positive_weight (xs : List ℕ) (hx : ∀ x ∈ xs, 0 < x) :
    ∀ v ∈ leaves xs, 0 < weight xs v := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  have hi' := List.mem_range.mp hi
  simp only [weight, Nat.succ_sub_one, List.getD_eq_getElem _ _ hi']
  exact hx _ (List.getElem_mem hi')

private def trim (xs : List ℕ) : List ℕ := xs.filter (· ≠ 0)

private theorem trim_sum (xs : List ℕ) : (trim xs).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : a = 0 <;> simp [trim, ha, ← ih]

private theorem trim_selection (xs : List ℕ) (K : ℕ) :
    (∃ s : List ℕ, s.Sublist (trim xs) ∧ s.sum = K) ↔
    ∃ s : List ℕ, s.Sublist xs ∧ s.sum = K := by
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs.trans List.filter_sublist, he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨trim s, hs.filter _, (trim_sum s).trans he⟩

private theorem numeric_star (xs : List ℕ) (K : ℕ) (hx : ∀ x ∈ xs, 0 < x)
    (ht : xs.sum = K * 2) (hK : 0 < K) :
    minimumCutLinearArrangementWeightedTreesDec
      (bitEncode (star (leaves xs) (weight xs) (xs.length + 1) K)) = true ↔
        ∃ s : List ℕ, s.Sublist xs ∧ s.sum = K := by
  classical
  have hw := star_wellFormed (leaves xs) (weight xs) (xs.length + 1) K
    (leaves_range xs) (positive_weight xs hx) hK
  simp only [minimumCutLinearArrangementWeightedTreesDec, bitDecode_bitEncode,
    decide_eq_true_eq, hw, true_and]
  rw [star_feasible _ _ _ _ (leaves_range xs), selection_iff]
  · rw [leaves_weights]
  · rwa [leaves_weights]

private abbrev Bits := List Bool

private theorem encode_list {α : Type*} [BitstringEncoding α] (xs : List α) :
    bitEncode xs = (xs.map (fun a => delimit (bitEncode a))).flatten := by
  change ((xs.map bitEncode).map delimit).flatten = _
  rw [List.map_map]
  rfl

private theorem encode_cons (a : ℕ) (xs : List ℕ) :
    bitEncode (a :: xs) = delimit (encodeNat a) ++ bitEncode xs := rfl

private theorem firstFrame_single (p : Bits) : firstFrame (delimit p) = p := by
  simpa only [List.append_nil] using firstFrame_delimit p []

private def positiveBits : Bits → Bits :=
  blocks [] (fun b => [true, b]) (fun last => if last.isNone then [] else [false])

private theorem positiveBits_encode (xs : List ℕ) :
    positiveBits (bitEncode xs) = bitEncode (trim xs) := by
  induction xs with
  | nil => simp [positiveBits, trim, encode_list]
  | cons a xs ih =>
    change positiveBits (delimit (encodeNat a) ++ bitEncode xs) = _
    unfold positiveBits at ih ⊢
    rw [blocks_frame, ih]
    by_cases ha : a = 0
    · simp [ha, trim, encodeNat, encodeNum]
    · have hn : encodeNat a ≠ [] := by
        intro he
        have := decode_encodeNat a
        rw [he] at this
        exact ha this.symm
      have hd : (encodeNat a).getLast?.isNone = false := by simp [hn]
      simp only [List.nil_append, hd, Bool.false_eq_true, ite_false]
      rw [← Cslib.Complexity.DenseSAT.Converter.delimit_eq]
      simp only [trim, List.filter_cons, ne_eq, ha, not_false_eq_true, decide_true,
        ite_true, encode_cons]

private def marks : Bits → Bits := blocks [] (fun _ => []) (fun _ => [false])

private theorem marks_encode (xs : List ℕ) :
    marks (bitEncode xs) = List.replicate xs.length false := by
  induction xs with
  | nil => simp [marks, encode_list]
  | cons a xs ih =>
    change marks (delimit (encodeNat a) ++ bitEncode xs) = _
    unfold marks at ih ⊢
    rw [blocks_frame, ih]
    simp [List.replicate_succ]

private theorem polyBinaryLength : IsPolyTime (fun s : Bits => encodeNat s.length) := by
  convert CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame using 2 with s
  simp only [Function.comp_apply, firstFrame_single]

private def edgeBits (xs : Bits) (i : ℕ) : Bits :=
  delimit (delimit (false :: encodeNat (i + 1)) ++ frameAt (encodeNat i) xs)

private theorem polyEdgeBits :
    IsPolyTime fun s => edgeBits (afterFrame s) (firstFrame s).length := by
  have hi := polyFirstFrame.comp polyBinaryLength
  have hn := polyEncodeAdd hi (polyConst (encodeNat 1))
  have hp := (polyAppend (polyConst [false]) hn).comp polyDelimit
  have hw := polyFrameAt hi polyAfterFrame
  convert (polyAppend hp hw).comp polyDelimit using 2 with s
  simp only [edgeBits, Function.comp_apply, decode_encodeNat, List.singleton_append]

private theorem frameAt_encode (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    frameAt (encodeNat i) (bitEncode xs) = encodeNat (xs.getD i 0) := by
  rw [encode_list]
  simp only [BinaryNatEncoding.bitEncode_nat]
  unfold frameAt
  rw [show (xs.map (fun a => delimit (encodeNat a))).flatten =
      ((xs.map encodeNat).map delimit).flatten by simp only [List.map_map, Function.comp_def],
    undelimitBlocks_flatten_delimit, decode_encodeNat]
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_map, List.getD_eq_getElem _ _ hi]

private theorem edges_encode (xs : List ℕ) :
    (List.range xs.length).flatMap (edgeBits (bitEncode xs)) =
      bitEncode ((star (leaves xs) (weight xs) (xs.length + 1) 1).2.1) := by
  rw [encode_list ((star (leaves xs) (weight xs) (xs.length + 1) 1).2.1)]
  change _ = (((leaves xs).map (fun v => ((0, v), weight xs v))).map
    (fun e => delimit (bitEncode e))).flatten
  simp only [leaves, List.map_map, Function.comp_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [edgeBits, frameAt_encode xs i (List.mem_range.mp hi)]
  change delimit (delimit (false :: encodeNat (i + 1)) ++ encodeNat (xs.getD i 0)) =
    delimit (delimit (delimit (encodeNat 0) ++ encodeNat i.succ) ++
      encodeNat (weight xs i.succ))
  simp [weight, show encodeNat 0 = [] from rfl, delimit]

private def buildStar (x : Bits) : Bits :=
  let xs := positiveBits (field false true x)
  let count := (marks xs).length
  delimit (encodeNat (count + 1)) ++
    (delimit ((List.range count).flatMap (edgeBits xs)) ++ field true false x)

private theorem polyBuildStar : IsPolyTime buildStar := by
  have hx : IsPolyTime fun x => positiveBits (field false true x) :=
    (polyField false true).comp (polyBlocks _ _ _)
  have hm : IsPolyTime fun x => marks (positiveBits (field false true x)) :=
    hx.comp (polyBlocks [] (fun _ => []) (fun _ => [false]))
  have hn : IsPolyTime fun x => List.replicate (marks (positiveBits (field false true x))).length
      false := by
    simpa only [Function.comp_def, Polynomial.eval_X, marks, positiveBits] using
      hm.comp (polySize Polynomial.X)
  have he : IsPolyTime fun x =>
      (List.range (marks (positiveBits (field false true x))).length).flatMap
        (edgeBits (positiveBits (field false true x))) := by
    have hf : IsPolyTime fun s =>
        edgeBits (positiveBits (field false true (afterFrame s))) (firstFrame s).length := by
      have hp := polyPack polyFirstFrame (polyAfterFrame.comp hx)
      simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit, positiveBits] using
        hp.comp polyEdgeBits
    exact polyFlatMapRange hn hf
  have hc := polyEncodeAdd (hm.comp polyBinaryLength) (polyConst (encodeNat 1))
  convert polyPack hc (polyPack he (polyField true false)) using 2 with x
  simp only [buildStar, positiveBits, marks, Function.comp_apply, decode_encodeNat]

private theorem buildStar_encode (xs : List ℕ) (K : ℕ) :
    buildStar (Cslib.Complexity.Karp.encodeSS xs K) =
      bitEncode (star (leaves (trim xs)) (weight (trim xs)) ((trim xs).length + 1) K) := by
  have he : xs.flatMap (fun a => delimit (encodeNat a)) = bitEncode xs := by
    simp only [encode_list, BinaryNatEncoding.bitEncode_nat, List.flatMap_def]
  simp only [buildStar, Cslib.Complexity.Karp.encodeSS, field_delimit,
    Bool.false_eq_true, ite_false, ite_true, List.nil_append, List.append_nil, he,
    positiveBits_encode, marks_encode, List.length_replicate, edges_encode]
  change delimit (encodeNat _) ++ (delimit (bitEncode _) ++ encodeNat K) = _
  rfl

private def convertStar (x : Bits) : Bits :=
  if decodeNat (field true false x) = 0 then
    bitEncode ((1, [], 1) : MinimumCutLinearArrangementWeightedTreesInstance)
  else buildStar x

private theorem polyConvertStar : IsPolyTime convertStar := by
  convert polyIte (polyNatEq (polyField true false) (polyConst []))
    (polyConst (bitEncode ((1, [], 1) : MinimumCutLinearArrangementWeightedTreesInstance)))
    polyBuildStar using 2 with x
  simp only [convertStar, show decodeNat [] = 0 from rfl, decide_eq_true_eq]

private theorem singleton_accepts :
    minimumCutLinearArrangementWeightedTreesDec
      (bitEncode ((1, [], 1) : MinimumCutLinearArrangementWeightedTreesInstance)) = true := by
  classical
  have ht : (Graph (1, [], 1)).IsTree := SimpleGraph.IsTree.of_subsingleton
  have hw : WellFormed (1, [], 1) := by simp [WellFormed, ht]
  have hf : MinimumCutLinearArrangementWeightedTreesFeasible (1, [], 1) := by
    refine ⟨[0], by decide, ?_⟩
    intro j hj
    omega
  simp [minimumCutLinearArrangementWeightedTreesDec, hw, hf]

private theorem convertStar_correct (as : List ℕ) :
    minimumCutLinearArrangementWeightedTreesDec
      (convertStar (Cslib.Complexity.Karp.encodeSS (as.map (· * 2)) as.sum)) = true ↔
        Partition.PartitionFeasible as := by
  classical
  by_cases hzero : as.sum = 0
  · have hp : Partition.PartitionFeasible as :=
      ⟨[], List.nil_sublist _, by simpa using hzero.symm⟩
    simp [convertStar, Cslib.Complexity.Karp.encodeSS, field_delimit, hzero,
      singleton_accepts, hp]
  · have ht : (trim (as.map (· * 2))).sum = as.sum * 2 := by
      rw [trim_sum]
      simpa using List.sum_map_mul_right as id 2
    have hx : ∀ x ∈ trim (as.map (· * 2)), 0 < x := by
      intro x hx
      have := (List.mem_filter.mp hx).2
      simpa only [decide_eq_true_eq, ne_eq, Nat.pos_iff_ne_zero] using this
    have hf : field true false (Cslib.Complexity.Karp.encodeSS (as.map (· * 2)) as.sum) =
        encodeNat as.sum := by simp [Cslib.Complexity.Karp.encodeSS, field_delimit]
    rw [convertStar, hf, decode_encodeNat, ite_eq_right hzero, buildStar_encode,
      numeric_star _ _ hx ht (Nat.pos_of_ne_zero hzero), trim_selection,
      ← Partition.feasible_iff_doubled_sublist]

private def reduce (x : Bits) : Bits :=
  convertStar (Partition.reduceToSubsetSum (Partition.reduceFromSubsetSum x))

private theorem polyReduce : IsPolyTime reduce :=
  (Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyConvertStar

private theorem reduce_correct (x : Bits) :
    Cslib.Complexity.Karp.subsetSumDec x =
      minimumCutLinearArrangementWeightedTreesDec (reduce x) := by
  classical
  obtain ⟨as, he⟩ : ∃ as : List ℕ, Partition.reduceFromSubsetSum x = bitEncode as := by
    unfold Partition.reduceFromSubsetSum
    cases Cslib.Complexity.Karp.SSVerify.decodeSS x with
    | none => exact ⟨[1], rfl⟩
    | some p => exact ⟨Partition.fromSubsetSum p.1 p.2, rfl⟩
  rw [Partition.reduceFromSubsetSum_correct, he, Bool.eq_iff_iff,
    Partition.partitionDec_bitEncode]
  simp only [reduce, he, Partition.reduceToSubsetSum, bitDecode_bitEncode]
  exact (convertStar_correct as).symm

end Helpers

/-- **SAT reduces to MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Monien and Sudborough (1988). -/
public theorem satDec_polyManyOneRed_minimumCutLinearArrangementWeightedTrees :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumCutLinearArrangementWeightedTreesDec
    := by
  obtain ⟨f, hf, he⟩ := Cslib.Complexity.Karp.subsetSumDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact ⟨reduce ∘ f, hf.comp polyReduce, fun x => (he x).trans (reduce_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees
