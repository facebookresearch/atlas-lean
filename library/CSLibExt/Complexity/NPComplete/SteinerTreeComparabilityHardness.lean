/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeComparabilityDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# SAT reduces to STEINER TREE IN GRAPHS (unit weights) on comparability graphs

This module proves `satDec_polyManyOneRed_steinerTreeComparability`: SAT has a polynomial-time
many-one reduction to STEINER TREE IN GRAPHS with unit weights on comparability graphs. The
reduction composes the library's reduction from SAT to VERTEX COVER with one from VERTEX COVER,
which is derived here.

## References

- [Garey and Johnson, *Computers and Intractability* (problem ND12)][garey1979computers]
  (not read; unverified): cited for problem `[ND12]` STEINER TREE IN GRAPHS and its equal-weight
  bipartite comment.
- [D. S. Johnson, *The NP-completeness column: an ongoing guide*][johnson1985np]
  (not read; unverified): cited for Table 1 listing unweighted STEINER TREE IN GRAPHS as
  NP-complete for comparability graphs.
- [H. Müller and A. Brandstädt, *The NP-completeness of Steiner tree and dominating set for chordal
  bipartite graphs*][muller1987steiner] (not read; unverified): cited for NP-completeness on
  chordal bipartite graphs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeComparability

open BitstringEncoding ComplexityTheory
open SteinerTree (SteinerTreeInstance SteinerTreeFeasible Graph)
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private abbrev Edges := List (ℕ × ℕ)

/-! ### The network -/

-- Join each vertex below `L` to a hub `L`, and give every listed edge a vertex of its own, joined
-- to both ends of the edge. All links lead from a vertex below `L` to one that is not.
private def links (L : ℕ) (es : Edges) : List (ℕ × ℕ × ℕ) :=
  (List.range L).map (fun v => (v, L, 1)) ++
    es.zipIdx.flatMap fun e => [(e.1.1, L + 1 + e.2, 1), (e.1.2, L + 1 + e.2, 1)]

-- The terminals are the hub, the edge vertices and `n`, which only the hub is adjacent to when the
-- edges have ends below `n < L`. A tree within the budget has room for `k` more vertices.
private def network (L n k : ℕ) (es : Edges) : SteinerTreeInstance :=
  (L + 1 + es.length, links L es, n :: L :: es.zipIdx.map (fun e => L + 1 + e.2),
    es.length + k + 1)

private theorem mem_links {L u v w : ℕ} {es : Edges} :
    (u, v, w) ∈ links L es ↔ w = 1 ∧ (u < L ∧ v = L ∨
      ∃ i e, es[i]? = some e ∧ (u = e.1 ∨ u = e.2) ∧ v = L + 1 + i) := by
  simp only [links, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_zipIdx_iff_getElem?, Prod.exists, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false]
  grind

section Network

variable {L n k : ℕ} {es : Edges} (hn : n < L) (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)

include hn he

private theorem sides {u v w : ℕ} (h : (u, v, w) ∈ links L es) :
    u < L ∧ L ≤ v ∧ v < L + 1 + es.length ∧ w = 1 := by
  obtain ⟨rfl, ⟨hu, rfl⟩ | ⟨i, e, hi, hu, rfl⟩⟩ := mem_links.mp h
  · omega
  · have := he e (List.mem_of_getElem? hi)
    have := (List.getElem?_eq_some_iff.mp hi).1
    omega

private theorem adj_iff {T : List (ℕ × ℕ × ℕ)} (hT : T ⊆ links L es)
    (u v : Fin (L + 1 + es.length)) :
    (Graph (network L n k es) T).Adj u v ↔ (u.val, v.val, 1) ∈ T ∨ (v.val, u.val, 1) ∈ T := by
  have unit (a b : ℕ) : (a, b) ∈ T.map (fun e => (e.1, e.2.1)) ↔ (a, b, 1) ∈ T := by
    refine ⟨fun h => ?_, fun h => List.mem_map_of_mem (f := fun e => (e.1, e.2.1)) h⟩
    obtain ⟨⟨c, d, w⟩, hm, heq⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain rfl := (sides hn he (hT hm)).2.2.2
    exact hm
  change u ≠ v ∧ ((u.val, v.val) ∈ T.map (fun e => (e.1, e.2.1)) ∨
    (v.val, u.val) ∈ T.map (fun e => (e.1, e.2.1))) ↔ _
  rw [unit, unit, and_iff_right_of_imp]
  rintro (h | h) rfl <;> have := sides hn he (hT h) <;> omega

private theorem weight_eq {T : List (ℕ × ℕ × ℕ)} (hT : T ⊆ links L es) :
    (T.map fun e => e.2.2).sum = T.length := by
  rw [List.map_congr_left fun e h => (sides hn he (hT h)).2.2.2]
  simp

private theorem wellFormed_network : WellFormed (network L n k es) := by
  have hne : es.zipIdx.Pairwise fun e f => e.2 ≠ f.2 := by
    rw [← List.pairwise_map (f := Prod.snd) (R := (· ≠ ·)), List.zipIdx_map_snd]
    exact List.nodup_range'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, by simp [network], by simp [network]⟩
  · refine List.nodup_append.mpr ⟨List.nodup_range.map fun _ _ h => (Prod.mk.inj h).1,
      List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_⟩
    · intro e hm
      have := (he e.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hm))).1
      simp [this.ne]
    · refine hne.imp fun {e f} h => ?_
      simp [List.disjoint_left, Function.onFun, h]
    · simp
      omega
  · rintro ⟨u, v, w⟩ h
    have := sides hn he h
    exact ⟨by simp [network]; omega, this.2.2.1, by simp; omega, by simp; omega⟩
  · rintro ⟨u, v, w⟩ h ⟨u', v', w'⟩ h' heq
    have := sides hn he h
    have := sides hn he h'
    simp only [Prod.mk.injEq] at heq ⊢
    omega
  · simp only [network, List.nodup_cons, List.mem_cons, List.mem_map, not_or, not_exists]
    refine ⟨⟨hn.ne, fun e h => by omega⟩, fun e h => by omega, List.pairwise_map.mpr ?_⟩
    exact hne.imp fun h => by omega
  · intro t ht
    simp only [network, List.mem_cons, List.mem_map] at ht ⊢
    rcases ht with rfl | rfl | ⟨e, hm, rfl⟩
    · omega
    · omega
    · have := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hm)).1
      omega
  · rintro ⟨u, v, w⟩ h
    exact (sides hn he h).2.2.2
  · -- Each vertex below `L` precedes its neighbours.
    refine ⟨fun u v => (Graph (network L n k es) (links L es)).Adj u v ∧ u.val < L ∧ L ≤ v.val,
      { irrefl := fun u h => by omega, trans := fun u v w h h' => by omega }, fun u v => ?_⟩
    refine ⟨fun h => ?_, fun h => h.elim (·.1) (·.1.symm)⟩
    rcases (adj_iff hn he (List.Subset.refl _) u v).mp h with hm | hm
    · exact .inl ⟨h, (sides hn he hm).1, (sides hn he hm).2.1⟩
    · exact .inr ⟨h.symm, (sides hn he hm).1, (sides hn he hm).2.1⟩

end Network

/-! ### Steiner trees and vertex covers -/

-- A component of the graph of a list has at most one vertex more than the list has entries.
private theorem ncard_component_le {i : SteinerTreeInstance} {T : List (ℕ × ℕ × ℕ)}
    (C : (Graph i T).ConnectedComponent) : C.supp.ncard ≤ T.length + 1 := by
  have h := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  let f (e : C.toSimpleGraph.edgeSet) : Sym2 ℕ := e.val.map fun v => v.val.val
  have hf : f.Injective := (Sym2.map.injective
    (Fin.val_injective.comp Subtype.val_injective)).comp Subtype.val_injective
  have hr : Set.range f ⊆ ↑(T.map fun e => s(e.1, e.2.1)).toFinset := by
    rintro _ ⟨⟨⟨u, v⟩, he⟩, rfl⟩
    have ha : (Graph i T).Adj u.val v.val := he
    simp only [Graph, edgeGraph, SimpleGraph.fromRel_adj, List.mem_map, Prod.mk.injEq] at ha
    simp only [f, List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq]
    obtain ⟨-, ⟨e, he, h₁, h₂⟩ | ⟨e, he, h₁, h₂⟩⟩ := ha
    · exact ⟨e, he, by rw [h₁, h₂]; rfl⟩
    · exact ⟨e, he, by rw [h₁, h₂, Sym2.eq_swap]; rfl⟩
  have hc := Set.ncard_le_ncard hr (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Set.ncard_range_of_injective hf] at hc
  have hl := List.toFinset_card_le (T.map fun e => s(e.1, e.2.1))
  rw [List.length_map] at hl
  exact h.trans (by omega)

private theorem feasible_iff {L n k : ℕ} {es : Edges} (hn : n < L)
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    SteinerTreeFeasible (network L n k es) ↔
      ∃ S : Finset ℕ, S.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S := by
  classical
  let N := L + 1 + es.length
  let R := (network L n k es).2.2.1
  let hub : Fin N := ⟨L, by omega⟩
  obtain ⟨-, -, -, hd, hR⟩ := (wellFormed_network (k := k) hn he).1
  constructor
  · -- Cover the edges by the vertices below `n` in the component `C` of the hub.
    rintro ⟨T, hT, hw, -, hc⟩
    let G := Graph (network L n k es) T
    let C := G.connectedComponentMk hub
    let W := C.supp.toFinset.image Fin.val
    have reach {t : ℕ} (ht : t ∈ R) : G.Reachable ⟨t, hR t ht⟩ hub :=
      hc t ht _ L (by simp [network]) hub.isLt
    have hW {v : Fin N} (h : G.Reachable v hub) : v.val ∈ W := Finset.mem_image_of_mem _
      (Set.mem_toFinset.mpr (SimpleGraph.ConnectedComponent.sound h))
    refine ⟨W.filter (· < n), ?_, fun e hm => ?_⟩
    · have hsub : R.toFinset ⊆ W.filter (¬ · < n) := fun t ht => by
        rw [List.mem_toFinset] at ht
        refine Finset.mem_filter.mpr ⟨hW (reach ht), ?_⟩
        simp only [R, network, List.mem_cons, List.mem_map] at ht
        omega
      have hcard := Finset.card_le_card hsub
      have hsum := Finset.card_filter_add_card_filter_not (s := W) (· < n)
      have hle : W.card ≤ T.length + 1 := Finset.card_image_le.trans
        ((Set.ncard_eq_toFinset_card' _).ge.trans (ncard_component_le C))
      rw [List.toFinset_card_of_nodup hd] at hcard
      rw [weight_eq hn he hT.subset] at hw
      simp only [network, List.length_cons, List.length_map, List.length_zipIdx] at hcard hw
      omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
      have ht := reach (t := L + 1 + i) (by simp [R, network, List.mem_zipIdx_iff_getElem?, hi])
      obtain ⟨w, hw⟩ := ht.nonempty_neighborSet_left fun h => by
        have : L + 1 + i = L := congrArg Fin.val h
        omega
      have hS (h : w.val < n) : w.val ∈ W.filter (· < n) :=
        Finset.mem_filter.mpr ⟨hW ((SimpleGraph.Adj.reachable hw).symm.trans ht), h⟩
      have hw : (L + 1 + i, w.val, 1) ∈ T ∨ (w.val, L + 1 + i, 1) ∈ T :=
        (adj_iff hn he hT.subset _ _).mp hw
      rcases hw with h | h
      · have := (sides hn he (hT.subset h)).1
        omega
      · obtain ⟨-, h | ⟨j, e, hj, h, hij⟩⟩ := mem_links.mp (hT.subset h)
        · omega
        obtain rfl : i = j := by omega
        obtain rfl : es[i] = e := by simpa [hi] using hj
        have := he _ hm
        rcases h with h | h <;> rw [← h]
        · exact .inl (hS (by omega))
        · exact .inr (hS (by omega))
  · -- Link the cover and `n` to the hub, and each edge vertex to one end of its edge in the cover.
    rintro ⟨S, hS, hit⟩
    let pick (e : ℕ × ℕ) := if e.1 ∈ S then e.1 else e.2
    let A := (List.range L).filter (· ∈ insert n S)
    let T := A.map (fun v => (v, L, 1)) ++ es.zipIdx.flatMap fun e => [(pick e.1, L + 1 + e.2, 1)]
    have hT : T.Sublist (links L es) := (List.filter_sublist.map _).append
      (List.Sublist.flatMap_right _ fun e _ => by dsimp only [pick]; split <;> simp)
    refine ⟨T, hT, ?_, hR, ?_⟩
    · have hA : A.length ≤ k + 1 := by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        exact (Finset.card_le_card fun v hv => of_decide_eq_true
          (List.mem_filter.mp (List.mem_toFinset.mp hv)).2).trans
            ((Finset.card_insert_le _ _).trans (by omega))
      rw [weight_eq hn he hT.subset]
      simp only [T, network, List.length_append, List.length_map, List.length_flatMap,
        List.length_singleton, List.map_const', List.length_zipIdx, List.sum_replicate_nat]
      omega
    · let G := Graph (network L n k es) T
      have link {u v : Fin N} (h : (u.val, v.val, 1) ∈ T) : G.Reachable u v :=
        ((adj_iff hn he hT.subset u v).mpr (.inl h)).reachable
      have spoke {v : Fin N} (hv : v.val < L) (hm : v.val ∈ insert n S) : G.Reachable v hub :=
        link (List.mem_append_left _ (List.mem_map.mpr ⟨v, by simpa [A, hv] using hm, rfl⟩))
      have reach (t : ℕ) (ht : t ∈ R) : G.Reachable ⟨t, hR t ht⟩ hub := by
        have ht' := ht
        simp only [R, network, List.mem_cons, List.mem_map] at ht'
        rcases ht' with rfl | rfl | ⟨⟨e, i⟩, hm, rfl⟩
        · exact spoke hn (by simp)
        · exact .rfl
        · have hp : pick e ∈ S ∧ pick e < L := by
            have hm := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hm)
            have := he e hm
            have := hit e hm
            grind
          have hl : (pick e, L + 1 + i, 1) ∈ T :=
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hm, by simp⟩)
          exact (link (u := ⟨pick e, by omega⟩) hl).symm.trans
            (spoke hp.2 (Finset.mem_insert_of_mem hp.1))
      exact fun a ha _ b hb _ => (reach a ha).trans (reach b hb).symm

-- The library's VERTEX COVER asks for exactly `k` vertices, which is no restriction for `k ≤ n`.
private theorem cover_iff {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) : (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover ↑s) ↔
      ∃ S : Finset ℕ, S.card ≤ k ∧ ∀ e ∈ edgesOfBits n bits, e.1 ∈ S ∨ e.2 ∈ S := by
  constructor
  · rintro ⟨s, rfl, hs⟩
    refine ⟨s.map Fin.valEmbedding, (Finset.card_map _).le, fun e he => ?_⟩
    obtain ⟨h₁, h₂⟩ := edge_increasing he
    have ha : (toGraph n bits).Adj ⟨e.1, h₁.trans h₂⟩ ⟨e.2, h₂⟩ :=
      ⟨fun h => h₁.ne (congrArg Fin.val h), (mem_edges hb h₁ h₂).mp he⟩
    exact (hs ha).imp (Finset.mem_map_of_mem Fin.valEmbedding)
      (Finset.mem_map_of_mem Fin.valEmbedding)
  · rintro ⟨S, hS, h⟩
    have hc : (S.preimage Fin.val (Fin.val_injective (n := n)).injOn).card ≤ k :=
      (Finset.card_le_card_of_injOn Fin.val (fun v hv => Finset.mem_preimage.mp hv)
        Fin.val_injective.injOn).trans hS
    obtain ⟨s, hs, hsk⟩ := Finset.exists_superset_card_eq hc (by simpa using hk)
    refine ⟨s, hsk, fun u v huv => ?_⟩
    wlog hlt : u < v generalizing u v
    · exact (this v u huv.symm (lt_of_le_of_ne (not_lt.mp hlt) huv.ne')).symm
    exact (h _ ((mem_edges hb hlt v.isLt).mpr huv.2)).imp
      (fun h => hs (Finset.mem_preimage.mpr h)) (fun h => hs (Finset.mem_preimage.mpr h))

/-! ### The map on bit strings -/

-- The length of the input exceeds the number of vertices it encodes and serves as `L`.
private def reduce (x : List Bool) : List Bool :=
  match decodeKG x with
  | some (k, n, bits) =>
    if bits.length = (pairs n).length ∧ k ≤ n then
      bitEncode (network x.length n k (edgesOfBits n bits))
    else []
  | none => []

-- The input followed by what `cliqueToDensest` reads off it: `n`, the edges, `k` and `k.choose 2`.
private abbrev Input := List Bool × ℕ × Edges × ℕ × ℕ

private theorem polyNetwork :
    PolyRaw fun a : Input => network a.1.length a.2.1 a.2.2.2.1 a.2.2.1 := by
  open PolyRaw in
  have hL : PolyRaw fun a : Input => a.1.length := comp fst length
  have hr : PolyRaw fun a : Input => List.range a.1.length := comp (f := Prod.fst) fst rangeLength
  have hes : PolyRaw fun a : Input => a.2.2.1 := comp (comp snd snd) fst
  have hk : PolyRaw fun a : Input => a.2.2.2.1 := comp (comp (comp snd snd) snd) fst
  have hm : PolyRaw fun a : Input => a.2.2.1.length := comp hes length
  have hv : PolyRaw fun p : Input × (ℕ × ℕ) × ℕ => p.1.1.length + 1 + p.2.2 :=
    natAdd (natAdd (comp (f := Prod.fst) fst hL) (const 1)) (comp snd snd)
  have hu : PolyRaw fun p : Input × (ℕ × ℕ) × ℕ => (p.1.1.length + 1 + p.2.2, 1) :=
    pair hv (const 1)
  have hs : PolyRaw fun p : Input × ℕ => (p.2, p.1.1.length, 1) :=
    pair snd (pair (comp (f := Prod.fst) fst hL) (const 1))
  exact pair (natAdd (natAdd hL (const 1)) hm) (pair (append (listMap hr hs)
      (listFlatMapIdx hes (cons (pair (comp (comp snd fst) fst) hu)
        (singleton (pair (comp (comp snd fst) snd) hu)))))
    (pair (cons (comp snd fst) (cons hL (listMapIdx hes hv))) (natAdd (natAdd hm hk) (const 1))))

private theorem polyReduce : IsPolyTime reduce := by
  obtain ⟨F, hF, hnet⟩ := polyNetwork
  have hd := isPolyTime_cliqueToDensest
  have hk := ((hd.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  convert polyIte (hd.comp polyIsEmpty) (polyConst []) (polyIte
    (polyNatLt (hd.comp polyFirstFrame) hk) (polyConst []) ((polyPack polyEncode hd).comp hF))
    using 2 with x
  cases hx : decodeKG x with
  | none => simp [reduce, cliqueToDensest, hx]
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    by_cases hb : bits.length = (pairs n).length
    · have h := hnet (x, n, edgesOfBits n bits, k, k.choose 2)
      have hne (p r : List Bool) : (delimit p ++ r).isEmpty = false := by cases p <;> rfl
      simp only [PolyRaw.encode_pair, PolyRaw.encode_nat] at h
      simp only [Function.comp_apply, reduce, cliqueToDensest, hx, hb, true_and, ite_true,
        PolyRaw.encode_pair, PolyRaw.encode_nat, firstFrame_delimit, afterFrame_delimit, h, hne,
        Computability.decode_encodeNat, decide_eq_true_eq, Bool.false_eq_true, ite_false,
        ← not_le, ite_not]
    · simp [reduce, cliqueToDensest, hx, hb]

private theorem reduce_correct (x : List Bool) :
    vertexCoverDec x = steinerTreeComparabilityDec (reduce x) := by
  have no : steinerTreeComparabilityDec [] = false := rfl
  unfold reduce
  cases hx : decodeKG x with
  | none => exact (kgDec_of_decodeKG_eq_none hx).trans no.symm
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    obtain rfl := decodeKG_eq_some_iff.mp hx
    rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · by_cases hk : k ≤ n
      · have hn : n < (encodeKG k n bits).length := by simp [encodeKG]; omega
        have he := fun e (h : e ∈ edgesOfBits n bits) => edge_increasing h
        simp only [hb, hk, and_self, ite_true, true_and, steinerTreeComparabilityDec,
          bitDecode_bitEncode, decide_eq_true_eq, wellFormed_network hn he, feasible_iff hn he,
          cover_iff hb hk]
      · simp only [hb, hk, and_false, ite_false, true_and, no, Bool.false_eq_true, iff_false]
        rintro ⟨s, rfl, -⟩
        exact hk (by simpa using s.card_le_univ)
    · simp [hb, no]

/-- **SAT reduces to STEINER TREE IN GRAPHS (unit weights) on comparability graphs.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND12], comment; Johnson (1985),
Table 1; Müller and Brandstädt (1987). -/
public theorem satDec_polyManyOneRed_steinerTreeComparability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec steinerTreeComparabilityDec :=
  ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeComparability
