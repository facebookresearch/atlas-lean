/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionedGraphIsomorphismDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap

/-!
# SAT reduces to PARTITIONED GRAPH ISOMORPHISM

The reduction, derived here, goes through VERTEX COVER. A graph and a number `K` are sent to a star
with as many edges as the graph, the graph itself and `K` parts. The star and the graph split into
`K` isomorphic parts exactly when at most `K` vertices cover the edges of the graph. Isolated
vertices give both graphs the same number of vertices, which the encoding writes in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionedGraphIsomorphism

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Numbering the leaves of the star -/

/-- The number whose binary digits are those of `w` followed by a leading one. -/
private def label (w : List Bool) : ℕ := decodeNat (w ++ [true])

private theorem encodeNat_label (w : List Bool) : encodeNat (label w) = w ++ [true] := by
  rw [label, ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  simp [Cslib.Complexity.FramedCNF.normalizeNat]

private theorem lt_label {a : ℕ} {w : List Bool} (h : (encodeNat a).length ≤ w.length) :
    a < label w := by
  rw [BinaryNatEncoding.length_encodeNat, Nat.size_le] at h
  refine h.trans_le (Nat.lt_size.mp ?_)
  simp [← BinaryNatEncoding.length_encodeNat, encodeNat_label]

/-- The leaf of the star that stands for the edge `e`. The center of the star is `0`. -/
private def leaf (e : ℕ × ℕ) : ℕ := label (bitEncode e)

private theorem leaf_pos (e : ℕ × ℕ) : 0 < leaf e :=
  Nat.pos_of_ne_zero (by simp [leaf, label, decodeNat_eq_zero_iff])

private theorem leaf_injective : Function.Injective leaf := fun a b h => by
  have h := congrArg encodeNat h
  rw [leaf, leaf, encodeNat_label, encodeNat_label, List.append_left_inj] at h
  simpa using congrArg (bitDecode (α := ℕ × ℕ)) h

/-! ### Splitting a star and a graph with as many edges -/

/-- The part `k` of the graph with the edges `g e`, when the edge `e` goes to the part `κ e`. -/
private def part {N K : ℕ} {E : Type} (κ : E → Fin K) (g : E → Fin N × Fin N) (k : Fin K) :
    SimpleGraph (Fin N) :=
  SimpleGraph.fromEdgeSet ((fun e => s((g e).1, (g e).2)) '' (κ ⁻¹' {k}))

private theorem partition {N K : ℕ} {E : Type} {L : List (ℕ × ℕ)} (κ : E → Fin K)
    {g : E → Fin N × Fin N} (hL : ∀ x y, (x.val, y.val) ∈ L ↔ ∃ e, g e = (x, y))
    (hg : Function.Injective fun e => s((g e).1, (g e).2)) :
    (Pairwise fun k l => Disjoint (part κ g k) (part κ g l)) ∧
      (⨆ k, part κ g k) = edgeGraph N L := by
  constructor
  · intro k l hne
    rw [SimpleGraph.disjoint_left]
    rintro x y ⟨⟨e, rfl, he⟩, -⟩ ⟨⟨e', rfl, he'⟩, -⟩
    exact hne (congrArg κ (hg (he.trans he'.symm)))
  · ext x y
    rw [SimpleGraph.iSup_adj, edgeGraph, SimpleGraph.fromRel_adj, hL, hL, ← exists_or]
    simp only [Prod.ext_iff, ← Sym2.eq_iff]
    constructor
    · rintro ⟨_, ⟨e, -, he⟩, hne⟩
      exact ⟨hne, e, he⟩
    · rintro ⟨hne, e, he⟩
      exact ⟨κ e, ⟨e, rfl, he⟩, hne⟩

private theorem part_iso {N K : ℕ} {E : Type} {κ : E → Fin K} {g h : E → Fin N × Fin N} {k : Fin K}
    (σ : Equiv.Perm (Fin N))
    (hσ : ∀ e, κ e = k → s(σ (g e).1, σ (g e).2) = s((h e).1, (h e).2)) :
    Nonempty (part κ g k ≃g part κ h k) := by
  have himage : (fun e => s((h e).1, (h e).2)) '' (κ ⁻¹' {k}) =
      Sym2.map σ '' ((fun e => s((g e).1, (g e).2)) '' (κ ⁻¹' {k})) := by
    rw [Set.image_image]
    exact Set.image_congr fun e he => (hσ e he).symm
  refine ⟨σ, fun {x y} => ?_⟩
  rw [part, part, SimpleGraph.fromEdgeSet_adj, SimpleGraph.fromEdgeSet_adj, himage, ← Sym2.map_mk,
    (Sym2.map.injective σ.injective).mem_set_image, σ.injective.ne_iff]

private theorem feasible_of_cover {N K : ℕ} {es : List (ℕ × ℕ)} (hN : 0 < N)
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < N) (hl : ∀ e ∈ es, leaf e < N) (c : Fin K → Fin N)
    (hc : ∀ e ∈ es, ∃ k, (c k).val = e.1 ∨ (c k).val = e.2) :
    PartitionedGraphIsomorphismFeasible (N, es.map fun e => (0, leaf e), N, es, K) := by
  let E := {e // e ∈ es}
  let ray (e : E) : Fin N × Fin N := (⟨0, hN⟩, ⟨leaf e.val, hl _ e.2⟩)
  let ends (e : E) : Fin N × Fin N :=
    (⟨e.val.1, (he _ e.2).1.trans (he _ e.2).2⟩, ⟨e.val.2, (he _ e.2).2⟩)
  have hray : Function.Injective fun e => (ray e).2 := fun _ _ h =>
    Subtype.ext (leaf_injective (congrArg Fin.val h))
  have hends : Function.Injective fun e => s((ends e).1, (ends e).2) := by
    rintro ⟨e, h⟩ ⟨e', h'⟩ heq
    have := he e h
    have := he e' h'
    simp only [ends, Sym2.eq_iff, Fin.mk.injEq] at heq
    exact Subtype.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  -- The edge `e` goes to the part `κ e`, and its endpoints are `c (κ e)` and `o e`.
  have hpart (e : E) : ∃ k o, s(c k, o) = s((ends e).1, (ends e).2) := by
    obtain ⟨k, h | h⟩ := hc _ e.2
    · exact ⟨k, _, congrArg (s(·, _)) (Fin.ext h)⟩
    · exact ⟨k, _, (congrArg (s(·, _)) (Fin.ext h)).trans Sym2.eq_swap⟩
  choose κ o ho using hpart
  obtain ⟨hd, hu⟩ := partition κ (g := ray) (L := es.map fun e => (0, leaf e))
    (fun x y => by simp only [ray, E, List.mem_map, Prod.mk.injEq, Fin.ext_iff, Subtype.exists,
      exists_prop]) fun _ _ h => hray (Sym2.congr_right.mp h)
  obtain ⟨hd', hu'⟩ := partition κ (g := ends) (L := es)
    (fun x y => by simp [ends, E, Fin.ext_iff]) hends
  refine ⟨_, _, hd, hu, hd', hu', fun k => ?_⟩
  -- Match the center of the star with `c k`, and the leaf of each edge `e` in the part with `o e`.
  let leaves : {e // κ e = k} ↪ Fin N := ⟨fun e => (ray e).2, fun _ _ h => Subtype.ext (hray h)⟩
  let others : {e // κ e = k} ↪ Fin N := ⟨fun e => o e, fun e e' h => Subtype.ext (hends (by
    dsimp only
    rw [← ho, ← ho, e.2, e'.2]
    exact congrArg (s(c k, ·)) h))⟩
  have hleaves : ⟨0, hN⟩ ∉ Set.range leaves := by
    rintro ⟨e, h⟩
    exact (leaf_pos e.val).ne' (congrArg Fin.val h)
  have hothers : c k ∉ Set.range others := by
    rintro ⟨e, h : o e = c k⟩
    have hd := ho e
    have := he _ e.val.2
    simp only [ends, e.2, h, Sym2.eq_iff, Fin.ext_iff] at hd
    omega
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _
    (leaves.optionElim _ hleaves).injective (others.optionElim _ hothers).injective
  refine part_iso σ fun e h => ?_
  rw [show σ (ray e).1 = c k from hσ none, show σ (ray e).2 = o e from hσ (some ⟨e, h⟩), ← h, ho]

private theorem cover_of_feasible {N K : ℕ} {es : List (ℕ × ℕ)} (hN : 0 < N)
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < N)
    (h : PartitionedGraphIsomorphismFeasible (N, es.map fun e => (0, leaf e), N, es, K)) :
    ∃ c : Fin K → Fin N, ∀ e ∈ es, ∃ k, (c k).val = e.1 ∨ (c k).val = e.2 := by
  obtain ⟨Gs, Hs, -, hG, -, hH, hi⟩ := h
  let φ (k : Fin K) : Gs k ≃g Hs k := (hi k).some
  -- The center of the star lies on every edge of the star, hence its images cover the graph.
  refine ⟨fun k => φ k ⟨0, hN⟩, fun e hm => ?_⟩
  obtain ⟨h₁, h₂⟩ := he e hm
  have ha : (edgeGraph N es).Adj ⟨e.1, h₁.trans h₂⟩ ⟨e.2, h₂⟩ :=
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => h₁.ne (congrArg Fin.val h), .inl hm⟩
  change (⨆ k, Hs k) = edgeGraph N es at hH
  rw [← hH, SimpleGraph.iSup_adj] at ha
  obtain ⟨k, hk⟩ := ha
  have hg := (le_iSup Gs k) ((φ k).symm.map_adj_iff.mpr hk)
  change (⨆ k, Gs k) = edgeGraph N _ at hG
  rw [hG, edgeGraph, SimpleGraph.fromRel_adj] at hg
  have center {v : Fin N} (hv : ((φ k).symm v).val = 0) : (φ k ⟨0, hN⟩).val = v.val := by
    rw [show (⟨0, hN⟩ : Fin N) = (φ k).symm v from Fin.ext hv.symm, RelIso.apply_symm_apply]
  refine ⟨k, hg.2.imp (fun h => ?_) fun h => ?_⟩ <;>
    obtain ⟨_, -, h⟩ := List.mem_map.mp h <;>
    exact center (congrArg Prod.fst h).symm

/-! ### The reduced instance -/

/-- The star with a leaf for each edge in `es`, the graph with the edges `es`, and `k` parts. A
graph without edges gets one part, as an instance with no parts is malformed. -/
private def target (N k : ℕ) (es : List (ℕ × ℕ)) : PartitionedGraphIsomorphismInstance :=
  (N, es.map fun e => (0, leaf e), N, es, if es.isEmpty then 1 else k)

private theorem target_iff {N k : ℕ} {es : List (ℕ × ℕ)} (hN : 0 < N) (hd : es.Nodup)
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < N) (hl : ∀ e ∈ es, leaf e < N) :
    partitionedGraphIsomorphismDec (bitEncode (target N k es)) = true ↔
      ∃ c : Fin (if es.isEmpty then 1 else k) → Fin N,
        ∀ e ∈ es, ∃ i, (c i).val = e.1 ∨ (c i).val = e.2 := by
  simp only [partitionedGraphIsomorphismDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨fun h => cover_of_feasible hN he h.2,
    fun ⟨c, hc⟩ => ⟨?_, feasible_of_cover hN he hl c hc⟩⟩
  have simple {L : List (ℕ × ℕ)} (hd : L.Nodup) (h : ∀ e ∈ L, e.1 < e.2 ∧ e.2 < N) :
      L.Nodup ∧ ∀ e ∈ L, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ L :=
    ⟨hd, fun e m => ⟨(h e m).1.trans (h e m).2, (h e m).2, (h e m).1.ne,
      fun m' => (h e m).1.not_gt (h _ m').1⟩⟩
  refine ⟨simple (hd.map fun a b h => leaf_injective (Prod.mk.inj h).2)
    (List.forall_mem_map.mpr fun e h => ⟨leaf_pos e, hl e h⟩), simple hd he, ?_⟩
  cases es with
  | nil => exact Nat.one_pos
  | cons e es => exact (hc e List.mem_cons_self).choose.pos

/-- The graph read off the adjacency bits has a vertex cover of `k` vertices exactly when `K`
vertices cover its edge list. Here `K` is `k`, or any number if there are no edges. -/
private theorem cover_iff {n k K N : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) (hN : n < N) (hK : edgesOfBits n bits ≠ [] → K = k) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      ∃ c : Fin K → Fin N, ∀ e ∈ edgesOfBits n bits, ∃ i, (c i).val = e.1 ∨ (c i).val = e.2 := by
  have lift {s : Finset (Fin n)} (h : ∀ i j : Fin n, (i.val, j.val) ∈ edgesOfBits n bits →
      i ∈ s ∨ j ∈ s) : (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
    intro i j ha
    rcases lt_or_gt_of_ne ha.1 with hij | hij
    · exact h i j ((mem_edges hb hij j.isLt).mpr ha.2)
    · exact (h j i ((mem_edges hb hij i.isLt).mpr (by rw [adjBits_comm]; exact ha.2))).symm
  by_cases h : edgesOfBits n bits = []
  · obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := k) (by simpa using hk)
    exact iff_of_true ⟨s, hs, lift (by simp [h])⟩ ⟨fun _ => ⟨n, hN⟩, by simp [h]⟩
  obtain rfl := hK h
  constructor
  · rintro ⟨s, hs, hc⟩
    refine ⟨fun i => ((s.equivFinOfCardEq hs).symm i).val.castLE hN.le, fun e he => ?_⟩
    obtain ⟨h₁, h₂⟩ := edge_increasing he
    have ha : (toGraph n bits).Adj ⟨e.1, h₁.trans h₂⟩ ⟨e.2, h₂⟩ :=
      ⟨fun h => h₁.ne (congrArg Fin.val h), (mem_edges hb h₁ h₂).mp he⟩
    exact (hc ha).elim (fun h => ⟨s.equivFinOfCardEq hs ⟨_, h⟩, .inl (by simp)⟩)
      fun h => ⟨s.equivFinOfCardEq hs ⟨_, h⟩, .inr (by simp)⟩
  · rintro ⟨c, hc⟩
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h
    have hn : 0 < n := Nat.zero_lt_of_lt (edge_increasing he).2
    let s := Finset.univ.image fun i => (⟨(c i).val % n, Nat.mod_lt _ hn⟩ : Fin n)
    obtain ⟨t, hst, -, ht⟩ := Finset.exists_subsuperset_card_eq (n := K) (Finset.subset_univ s)
      (Finset.card_image_le.trans (by simp)) (by simpa using hk)
    refine ⟨t, ht, lift fun i j he => ?_⟩
    obtain ⟨l, h⟩ := hc _ he
    refine h.imp (fun h => ?_) fun h => ?_ <;>
      exact hst (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, Fin.ext (by
        simp only [h, Nat.mod_eq_of_lt (Fin.isLt _)])⟩)

/-! ### The reduction on bit strings -/

/-- The map from the code of an edge list to the code of the edges of the star. -/
private def starCode : List Bool → List Bool :=
  blocks [true, false] (fun b => [true, b]) fun _ => [true, true, false]

private theorem starCode_bitEncode (es : List (ℕ × ℕ)) :
    starCode (bitEncode es) = bitEncode (es.map fun e => (0, leaf e)) := by
  induction es with
  | nil => exact blocks_nil _ _ _
  | cons e es ih =>
    have h : bitEncode (0, leaf e) = false :: (bitEncode e ++ [true]) :=
      congrArg (delimit (encodeNat 0) ++ ·) (encodeNat_label _)
    rw [bitEncode_cons, starCode, blocks_frame, ← starCode, ih, List.map_cons, bitEncode_cons, h,
      delimit, Cslib.Complexity.PolynomialEncoding.FrameMap.delimit_append]
    rfl

/-- The reduction from VERTEX COVER. It takes the vertex count `n`, the edge list `es` and the cover
size `k` from the output of `cliqueToDensest`. Malformed instances and those with `n < k` go to the
empty string. -/
private def reduce (x : List Bool) : List Bool :=
  let s := cliqueToDensest x
  let n := firstFrame s
  let es := firstFrame (afterFrame s)
  let k := firstFrame (afterFrame (afterFrame s))
  if s.isEmpty || decide (decodeNat n < decodeNat k) then [] else
    delimit (s ++ [true]) ++ (delimit (starCode es) ++ (delimit (s ++ [true]) ++
      (delimit es ++ if es.isEmpty then [true] else k)))

private theorem isPolyTime_reduce : IsPolyTime reduce := by
  have hs := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have hes := (hs.comp polyAfterFrame).comp polyFirstFrame
  have hk := ((hs.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hN := polyAppend hs (polyConst [true])
  exact polyIte (IsPolyTime.combine Bool.or (hs.comp polyIsEmpty)
      (polyNatLt (hs.comp polyFirstFrame) hk)) (polyConst [])
    (polyPack hN (polyPack (hes.comp (polyBlocks _ _ _)) (polyPack hN (polyPack hes
      (polyIte (hes.comp polyIsEmpty) (polyConst [true]) hk)))))

private theorem reduce_encodeKG {k n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) : ∃ N, n < N ∧
      (∀ e ∈ edgesOfBits n bits, leaf e < N) ∧ reduce (encodeKG k n bits) =
        if n < k then [] else bitEncode (target N k (edgesOfBits n bits)) := by
  generalize hes : edgesOfBits n bits = es
  let s := delimit (encodeNat n) ++ (delimit (bitEncode es) ++
    (delimit (encodeNat k) ++ encodeNat (k.choose 2)))
  have hs : cliqueToDensest (encodeKG k n bits) = s := by
    simp only [cliqueToDensest, decodeKG_encodeKG, hb, ite_true, hes]
    rfl
  refine ⟨label s, lt_label ?_, fun e he => lt_label ?_, ?_⟩
  · simp only [s, List.length_append, length_delimit]
    omega
  · have h : (delimit (bitEncode e)).length ≤ (bitEncode es).length := by
      rw [bitEncode_eq_flatMap, List.flatMap_def]
      exact (List.sublist_flatten_of_mem
        (List.mem_map_of_mem (f := fun e => delimit (bitEncode e)) he)).length_le
    simp only [s, leaf, encodeNat_label, List.length_append, length_delimit,
      List.length_singleton] at h ⊢
    omega
  · have hempty (p r : List Bool) : (delimit p ++ r).isEmpty = false := by cases p <;> rfl
    have hk : (if (bitEncode es).isEmpty then [true] else encodeNat k) =
        encodeNat (if es.isEmpty then 1 else k) := by
      cases es with
      | nil => exact (by decide : [true] = encodeNat 1)
      | cons e es => simp [bitEncode_cons, hempty]
    simp only [reduce, hs, show s.isEmpty = false from hempty _ _, Bool.false_or,
      decide_eq_true_eq]
    simp only [s, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, starCode_bitEncode, hk]
    rw [← encodeNat_label]
    rfl

private theorem vertexCoverDec_eq (x : List Bool) :
    vertexCoverDec x = partitionedGraphIsomorphismDec (reduce x) := by
  have reject (h : cliqueToDensest x = []) :
      partitionedGraphIsomorphismDec (reduce x) = false := by
    rw [reduce, h]
    rfl
  cases hx : decodeKG x with
  | none =>
    rw [reject (by rw [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    obtain rfl := decodeKG_eq_some_iff.mp hx
    by_cases hb : bits.length = (pairs n).length
    · obtain ⟨N, hn, hl, h⟩ := reduce_encodeKG (k := k) hb
      rw [h, Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
      split
      next hk =>
        refine iff_of_false ?_ Bool.false_ne_true
        rintro ⟨s, rfl, -⟩
        exact hk.not_ge (by simpa using s.card_le_univ)
      next hk =>
        exact (cover_iff hb (not_lt.mp hk) hn fun h => by simp [h]).trans
          (target_iff (Nat.zero_lt_of_lt hn) ((pairs_nodup n).sublist (edges_sublist n bits))
            (fun e h => (edge_increasing h).imp_right (·.trans hn)) hl).symm
    · rw [reject (by simp [cliqueToDensest, hb]), Bool.eq_false_iff, vertexCoverDec, ne_eq,
        kgDec_encodeKG_eq_true]
      exact fun h => hb h.1

/-- **SAT reduces to PARTITIONED GRAPH ISOMORPHISM.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson, NP-completeness column (1982), problem [2]; Yao
(1979). -/
public theorem satDec_polyManyOneRed_partitionedGraphIsomorphism :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionedGraphIsomorphismDec :=
  ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans ⟨reduce, isPolyTime_reduce, vertexCoverDec_eq⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionedGraphIsomorphism
