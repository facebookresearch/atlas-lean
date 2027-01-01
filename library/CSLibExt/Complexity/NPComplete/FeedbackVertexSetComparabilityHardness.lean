/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetComparabilityDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.List.Enum

/-!
# FEEDBACK VERTEX SET on comparability graphs is NP-complete

INSTANCE: a comparability graph `G = (V, E)` (finite, simple, undirected) and a nonnegative
integer `K`.
QUESTION: is there a set `V' ⊆ V` with `|V'| ≤ K` such that `G - V'` is a forest, that is,
`V'` meets every cycle of `G`?

A comparability graph is a graph with a transitive orientation, i.e. the comparability graph of a
partial order; this is `ComparabilityGraphSandwich.IsComparabilityGraph` from
`MathlibExt.Combinatorics.SimpleGraph.Comparability` (some strict partial order `r`
on the vertices, Mathlib's `IsStrictOrder`, makes two vertices adjacent exactly when they are
comparable under `r`). The instance, its well-formedness and the question are those of the
undirected FEEDBACK VERTEX SET (`CSLibExt.Complexity.NPComplete.FeedbackVertexSetDefs`: a
simple graph on `Fin n` given by an edge list and the bound `K`; the question asks for at most
`K` vertices whose removal leaves an acyclic induced subgraph, Mathlib's
`SimpleGraph.IsAcyclic`). The restriction adds that the graph is a comparability graph (ISGCI
class `gc_72`).

Every bipartite graph is a comparability graph: ordering each vertex of one side below its
neighbors on the other side is a strict partial order (there are no chains of length 2, so
transitivity holds vacuously) whose comparable pairs are exactly the edges. Brandstädt, Brito,
Klein, Nogueira and Protti prove that finding a minimum cycle transversal (a feedback vertex set)
is NP-hard even for bipartite graphs with maximum degree four; the graphs their reduction outputs
are bipartite, hence comparability graphs, so it is a reduction to this problem. Membership in
NP: the certificate is `V'` together with a transitive orientation of `G` (one direction for each
edge); the verifier checks that the orientation is transitive and that `G - V'` is acyclic, both
in polynomial time.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The definitions are in `CSLibExt.Complexity.NPComplete.FeedbackVertexSetComparabilityDefs` and
membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.FeedbackVertexSetComparabilityMemNP`. This module states the
remaining polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetComparability

open FeedbackVertexSet (FeedbackVertexSetInstance FeedbackVertexSetFeasible Graph)
open DensestKSubgraph (DensestKSubgraphInstance)
open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect

private abbrev Edges := List (ℕ × ℕ)

private def square (n : ℕ) (p : (ℕ × ℕ) × ℕ) : Edges :=
  let y := n + 2 * p.2
  [(p.1.1, y), (p.1.1, y + 1), (p.1.2, y), (p.1.2, y + 1)]

private def output (n : ℕ) (es : Edges) (k : ℕ) : FeedbackVertexSetInstance :=
  (n + 2 * es.length, es.zipIdx.flatMap (square n), k)

private def Valid (n : ℕ) (es : Edges) : Prop := ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

private def Covers (es : Edges) (S : Finset ℕ) : Prop := ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S

private theorem mem_square {n x y : ℕ} {p : (ℕ × ℕ) × ℕ} :
    (x, y) ∈ square n p ↔ (x = p.1.1 ∨ x = p.1.2) ∧
      (y = n + 2 * p.2 ∨ y = n + 2 * p.2 + 1) := by
  simp only [square, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
  tauto

private theorem crosses {n x y : ℕ} {es : Edges} (h : Valid n es)
    (he : (x, y) ∈ es.zipIdx.flatMap (square n)) :
    x < n ∧ n ≤ y ∧ y < n + 2 * es.length := by
  obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp he
  have := h p.1 (List.fst_mem_of_mem_zipIdx hp)
  have := List.snd_lt_of_mem_zipIdx hp
  have := mem_square.mp hm
  omega

private theorem wellFormed_output {n : ℕ} {es : Edges} (h : Valid n es) (k : ℕ) :
    WellFormed (output n es k) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (es.zipIdx.flatMap (square n)).Nodup
    rw [List.nodup_flatMap, List.pairwise_iff_getElem]
    constructor
    · intro p hp
      have hne := (h p.1 (List.fst_mem_of_mem_zipIdx hp)).1.ne
      simp [square, hne]
    · intro i j hi hj hij
      apply List.disjoint_left.mpr
      rintro ⟨x, y⟩ hx hy
      have h₁ := (mem_square.mp hx).2
      have h₂ := (mem_square.mp hy).2
      simp only [List.getElem_zipIdx, zero_add] at h₁ h₂
      omega
  · rintro ⟨x, y⟩ he
    have hc := crosses h he
    change x < n + 2 * es.length ∧ y < n + 2 * es.length ∧ x ≠ y ∧
      (y, x) ∉ es.zipIdx.flatMap (square n)
    exact ⟨by omega, hc.2.2, by omega, fun hr => hc.2.1.not_gt (crosses h hr).1⟩
  · refine ⟨fun x y => (x.val, y.val) ∈ es.zipIdx.flatMap (square n),
      { irrefl := ?_, trans := ?_ }, ?_⟩
    · intro a ha
      exact (crosses h ha).2.1.not_gt (crosses h ha).1
    · intro a b c hab hbc
      exact ((crosses h hab).2.1.not_gt (crosses h hbc).1).elim
    · intro a b
      refine ⟨And.right, fun he => ⟨?_, he⟩⟩
      rintro rfl
      have hc := crosses h (or_self_iff.mp he)
      exact hc.2.1.not_gt hc.1

-- The index of an edge is determined by either of its two new vertices.
private theorem unique_survivor {n x y z : ℕ} {es : Edges} {S : Finset ℕ} (hc : Covers es S)
    (hx : (x, y) ∈ es.zipIdx.flatMap (square n)) (hz : (z, y) ∈ es.zipIdx.flatMap (square n))
    (hxs : x ∉ S) (hzs : z ∉ S) : x = z := by
  rw [List.mem_flatMap, List.exists_mem_zipIdx'] at hx hz
  obtain ⟨i, hi, hxi⟩ := hx
  obtain ⟨j, hj, hzj⟩ := hz
  obtain ⟨hx, hy⟩ := mem_square.mp hxi
  obtain ⟨hz, hy'⟩ := mem_square.mp hzj
  dsimp only at hx hy hz hy'
  obtain rfl : i = j := by omega
  rcases hc _ (List.getElem_mem hi) with hs | hs
  · exact (hx.resolve_left (by rintro rfl; contradiction)).trans
      (hz.resolve_left (by rintro rfl; contradiction)).symm
  · exact (hx.resolve_right (by rintro rfl; contradiction)).trans
      (hz.resolve_right (by rintro rfl; contradiction)).symm

private theorem feasible_of_cover {n k : ℕ} {es : Edges} {S : Finset ℕ} (h : Valid n es)
    (hs : S.card ≤ k) (hc : Covers es S) : FeedbackVertexSetFeasible (output n es k) := by
  classical
  let D := S.preimage (Fin.val : Fin (n + 2 * es.length) → ℕ) Fin.val_injective.injOn
  refine ⟨D, ?_, ?_⟩
  · change D.card ≤ k
    unfold D
    rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans hs
  intro v p hp
  obtain ⟨w, hw, hw'⟩ : ∃ w ∈ p.support, n ≤ w.val.val := by
    rcases (p.adj_snd hp.not_nil).2 with he | he
    · exact ⟨p.snd, p.getVert_mem_support _, (crosses h he).2.1⟩
    · exact ⟨v, p.start_mem_support, (crosses h he).2.1⟩
  have hq := hp.rotate hw
  let q := p.rotate w hw
  have incoming {a : {x : Fin (n + 2 * es.length) // x ∈ Dᶜ}}
      (ha : (Graph (output n es k)).Adj w.val a.val) :
      (a.val.val, w.val.val) ∈ es.zipIdx.flatMap (square n) :=
    ha.2.resolve_left fun he => hw'.not_gt (crosses h he).1
  apply hq.snd_ne_penultimate
  apply Subtype.ext
  apply Fin.ext
  exact unique_survivor hc (incoming (a := q.snd) (q.adj_snd hq.not_nil))
    (incoming (a := q.penultimate) (q.adj_penultimate hq.not_nil).symm)
    (fun hs => Finset.mem_compl.mp q.snd.property (Finset.mem_preimage.mpr hs))
    (fun hs => Finset.mem_compl.mp q.penultimate.property (Finset.mem_preimage.mpr hs))

private theorem common_neighbor_unique {V : Type} {G : SimpleGraph V} (h : G.IsAcyclic)
    {a b u v : V} (hne : a ≠ b) (hau : G.Adj a u) (hbu : G.Adj b u)
    (hav : G.Adj a v) (hbv : G.Adj b v) : u = v := by
  let path (w : V) (ha : G.Adj a w) (hb : G.Adj b w) : G.Path a b :=
    ⟨.cons ha (.cons hb.symm .nil), SimpleGraph.Walk.IsPath.mk' (by simp [ha.ne, hne, hb.ne'])⟩
  exact congrArg (fun p : G.Path a b => p.val.snd)
    ((h.subsingleton_path a b).elim (path u hau hbu) (path v hav hbv))

private theorem cover_of_feasible {n k : ℕ} {es : Edges} (h : Valid n es)
    (hf : FeedbackVertexSetFeasible (output n es k)) :
    ∃ S : Finset ℕ, S.card ≤ k ∧ Covers es S := by
  obtain ⟨D, hd, hg⟩ := hf
  let charge (x : ℕ) := if x < n then x else (es.getD ((x - n) / 2) (0, 0)).1
  let S := D.image fun v => charge v.val
  refine ⟨S, Finset.card_image_le.trans hd, ?_⟩
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨huv, hv⟩ := h _ he
  by_contra! missed
  let lift (x : ℕ) (hx : x < n + 2 * es.length) (hs : charge x ∉ S) :
      {v : Fin (output n es k).1 // v ∈ Dᶜ} :=
    ⟨⟨x, hx⟩, Finset.mem_compl.mpr fun hm => hs (Finset.mem_image.mpr ⟨_, hm, rfl⟩)⟩
  have fresh (y : ℕ) (hy : y = n + 2 * i ∨ y = n + 2 * i + 1) : charge y ∉ S := by
    unfold charge
    rw [ite_eq_right (by omega), show (y - n) / 2 = i by omega,
      List.getD_eq_getElem _ _ hi]
    exact missed.1
  let u := lift es[i].1 (by omega)
    (by simpa only [charge, ite_eq_left (huv.trans hv)] using missed.1)
  let v := lift es[i].2 (by omega)
    (by simpa only [charge, ite_eq_left hv] using missed.2)
  let a := lift (n + 2 * i) (by omega) (fresh _ (.inl rfl))
  let b := lift (n + 2 * i + 1) (by omega) (fresh _ (.inr rfl))
  have link (x y : {v : Fin (output n es k).1 // v ∈ Dᶜ})
      (hx : x.val.val = es[i].1 ∨ x.val.val = es[i].2)
      (hy : y.val.val = n + 2 * i ∨ y.val.val = n + 2 * i + 1) :
      ((Graph (output n es k)).induce (↑Dᶜ : Set (Fin (output n es k).1))).Adj x y := by
    refine ⟨fun eq => ?_, .inl ?_⟩
    · have : x.val.val = y.val.val := congrArg Fin.val eq
      omega
    · change (x.val.val, y.val.val) ∈ es.zipIdx.flatMap (square n)
      rw [List.mem_flatMap, List.exists_mem_zipIdx']
      exact ⟨i, hi, mem_square.mpr ⟨hx, hy⟩⟩
  have hab := common_neighbor_unique hg
    (show u ≠ v from fun eq => huv.ne (congrArg (fun w => w.val.val) eq))
    (link u a (.inl rfl) (.inl rfl)) (link v a (.inr rfl) (.inl rfl))
    (link u b (.inl rfl) (.inr rfl)) (link v b (.inr rfl) (.inr rfl))
  exact Nat.ne_of_lt (Nat.lt_succ_self (n + 2 * i)) (congrArg (fun w => w.val.val) hab)

private theorem feasible_iff {n : ℕ} {es : Edges} (h : Valid n es) (k : ℕ) :
    FeedbackVertexSetFeasible (output n es k) ↔ ∃ S : Finset ℕ, S.card ≤ k ∧ Covers es S :=
  ⟨cover_of_feasible h, fun ⟨_, hs, hc⟩ => feasible_of_cover h hs hc⟩

private theorem vertexCover_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    vertexCoverDec (encodeKG k n bits) = true ↔
      ∃ S : Finset ℕ, S.card ≤ k ∧ Covers (edgesOfBits n bits) S := by
  classical
  rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  constructor
  · rintro ⟨s, rfl, hc⟩
    refine ⟨s.image Fin.val, Finset.card_image_le, ?_⟩
    rintro ⟨u, v⟩ he
    obtain ⟨huv, hv⟩ := edge_increasing he
    let a : Fin n := ⟨u, huv.trans hv⟩
    let b : Fin n := ⟨v, hv⟩
    have hab : (toGraph n bits).Adj a b :=
      ⟨fun eq => huv.ne (congrArg Fin.val eq), (mem_edges hb huv hv).mp he⟩
    exact (hc hab).imp (fun ha => Finset.mem_image_of_mem Fin.val ha)
      (fun hb' => Finset.mem_image_of_mem Fin.val hb')
  · rintro ⟨S, hs, hc⟩
    let s := S.preimage (Fin.val : Fin n → ℕ) Fin.val_injective.injOn
    have hsk : s.card ≤ k := by
      unfold s
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hs
    obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hsk
      (by simpa using hk)
    have hit {u v : Fin n} (huv : u < v) (h : (toGraph n bits).Adj u v) : u ∈ t ∨ v ∈ t :=
      (hc _ ((mem_edges hb huv v.isLt).mpr h.2)).imp
        (fun hu => hst (Finset.mem_preimage.mpr hu)) (fun hv => hst (Finset.mem_preimage.mpr hv))
    refine ⟨t, ht, fun u v h => ?_⟩
    rcases lt_or_gt_of_ne h.ne with huv | hvu
    · exact hit huv h
    · exact (hit hvu h.symm).symm

private def convert (a : DensestKSubgraphInstance) : List Bool :=
  if decide (a.1 < a.2.2.1) then [] else bitEncode (output a.1 a.2.1 a.2.2.1)

private def reduce (x : List Bool) := (bitDecode (cliqueToDensest x)).elim [] convert

private theorem polyReduce : IsPolyTime reduce := by
  have hn : PolyRaw (fun a : DensestKSubgraphInstance => a.1) := PolyRaw.fst
  have he : PolyRaw (fun a : DensestKSubgraphInstance => a.2.1) := PolyRaw.snd_fst
  have hk : PolyRaw (fun a : DensestKSubgraphInstance => a.2.2.1) :=
    PolyRaw.snd_snd.comp PolyRaw.fst
  have edges : PolyRaw (fun a : DensestKSubgraphInstance => a.2.1.zipIdx.flatMap (square a.1)) := by
    apply PolyRaw.listFlatMapIdx (f := fun a => square a.1) he
    have hy : PolyRaw (fun p : DensestKSubgraphInstance × (ℕ × ℕ) × ℕ =>
        p.1.1 + 2 * p.2.2) :=
      (PolyRaw.fst.comp hn).natAdd ((PolyRaw.const 2).natMul PolyRaw.snd_snd)
    have hx : PolyRaw (fun p : DensestKSubgraphInstance × (ℕ × ℕ) × ℕ => p.2.1.1) :=
      PolyRaw.snd_fst.comp PolyRaw.fst
    have hz : PolyRaw (fun p : DensestKSubgraphInstance × (ℕ × ℕ) × ℕ => p.2.1.2) :=
      PolyRaw.snd_fst.comp PolyRaw.snd
    have hy' := hy.comp PolyRaw.succ
    exact (hx.pair hy).cons ((hx.pair hy').cons ((hz.pair hy).cons (hz.pair hy').singleton))
  have ho : PolyRaw (fun a : DensestKSubgraphInstance => output a.1 a.2.1 a.2.2.1) :=
    (hn.natAdd ((PolyRaw.const 2).natMul (he.comp PolyRaw.length))).pair (edges.pair hk)
  have enc : PolyRaw (bitEncode (α := FeedbackVertexSetInstance)) :=
    ⟨bitEncode, KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
  have hc : PolyRaw convert :=
    ((hn.pair hk).comp PolyRaw.natLt).ite PolyRaw.nil (ho.comp enc)
  have pc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have pd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  exact CliqueReduction.isPolyTime_cliqueToDensest.comp (PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list pc) pc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list pd) pd)) hc [])

private theorem correct (x : List Bool) :
    vertexCoverDec x = feedbackVertexSetComparabilityDec (reduce x) := by
  have good {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
      vertexCoverDec (encodeKG k n bits) =
        feedbackVertexSetComparabilityDec (bitEncode (output n (edgesOfBits n bits) k)) := by
    have h : Valid n (edgesOfBits n bits) := fun _ he => edge_increasing he
    rw [Bool.eq_iff_iff, vertexCover_iff hb hk]
    simp only [feedbackVertexSetComparabilityDec, bitDecode_bitEncode, decide_eq_true_eq,
      and_iff_right (wellFormed_output h k), feasible_iff h k]
  cases hx : decodeKG x with
  | none =>
    rw [reduce, cliqueToDensest, hx, vertexCoverDec, kgDec_of_decodeKG_eq_none hx]
    rfl
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    obtain rfl := decodeKG_eq_some_iff.mp hx
    rw [reduce, cliqueToDensest, decodeKG_encodeKG]
    dsimp only
    by_cases hb : bits.length = (pairs n).length
    · rw [ite_eq_left hb, bitDecode_bitEncode, Option.elim_some, convert]
      simp only [decide_eq_true_eq]
      split
      · rename_i hk
        rw [show feedbackVertexSetComparabilityDec [] = false from rfl, Bool.eq_false_iff,
          ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
        rintro ⟨_, s, rfl, _⟩
        exact hk.not_ge (by simpa using Finset.card_le_univ s)
      · exact good hb (by omega)
    · rw [ite_eq_right hb]
      change vertexCoverDec _ = false
      rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
      exact fun h => hb h.1

/-- **SAT reduces to FEEDBACK VERTEX SET on comparability graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT7]; Brandstädt, Brito, Klein,
Nogueira and Protti (2013). -/
public theorem satDec_polyManyOneRed_feedbackVertexSetComparability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetComparabilityDec :=
  (vertexCoverDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, polyReduce, correct⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetComparability
