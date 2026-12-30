/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KSpanningTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-!
# K-SPANNING TREE belongs to NP

A certificate is a pair of lists. The first gives each entry of the edge list a tag. The second
lists the vertices of a tree, in increasing order, as records `(v, d, j, s)`: the vertex `v`, a
depth `d`, the index `j` of an entry of the edge list, the parent edge of `v`, and a running weight
`s`. The first record is the root. The check `check i c` asks that

* `0 < k ≤ n` and `0 < K`, and every entry has distinct endpoints below `n`;
* the tags are positive and strictly increasing, two entries with the same endpoints have the
  same tag, and no entry is another one reversed (so the edge list describes a simple graph);
* there are at least `k` records, each with `v < n` and `s ≤ K`, and each record after the first
  has a larger vertex than the record before it, a parent edge joining it to a record of smaller
  depth, and a running weight equal to the running weight before it plus the weight of its parent
  edge.

Vertices, `n`, `k` and weights are only compared and added, never enumerated, so the certificate
stays short when `n` or `K` is large: a tree has one vertex more than it has edges, so at most one
more than the entries of the edge list.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance and a subtree
  (the listed vertices with their parent edges: every vertex reaches the root along parent edges,
  and there is one edge fewer than vertices) with at least `k` vertices and weight at most `K`. A
  well-formed instance with such a subtree passes the certificate that tags the entries
  `1, 2, …`, roots the tree at its least vertex, takes distances to the root as depths and the
  next vertex on a shortest walk to the root (`SimpleGraph.exists_parent`) as parent; on an
  encoding `x` it has at most `30 (|x| + 1)²` bits (`length_certificate_le`).
* `checkPoly`: the decoded-input tests pair each tag with its edge and check consecutive records
  by index. The running weight is checked by binary addition.
* `kSpanningTree_mem_NP`: K-SPANNING TREE belongs to NP.

## Credits

This module follows the layout of `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`:
its module documentation, its section headings and the steps of its proof. `length_certificate_le`
is adapted from its `length_certificateOf_le_of_decode`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KSpanningTree

open BoundedDiameterSpanningTree (BoundedDiameterSpanningTreeInstance endpoints Graph weight)
open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)
open MaximumWeightConnectedSubgraph (size_decodeNat_le)
open DecodedInputTests (Reads Checks mem_NP_of_checks)

/-! ### The check on decoded instances -/

/-- An entry `(u, v, w)` of the edge list: the edge `{u, v}` with weight `w`. -/
private abbrev Edge := ℕ × ℕ × ℕ

/-- The record `(v, d, j, s)` of a tree vertex: the vertex `v`, its depth `d`, the index `j` of the
entry of its parent edge, and its running weight `s`. -/
private abbrev Rec := ℕ × ℕ × ℕ × ℕ

/-- The certificate: a tag for each entry of the edge list, and the records of the tree vertices. -/
private abbrev Certificate := List ℕ × List Rec

/-- The entry at index `j`, and `(0, 0, 0)` past the end. -/
private def edgeAt (E : List Edge) (j : ℕ) : Edge := E.getD j (0, 0, 0)

/-- The entry `e` joins `a` and `b`. -/
private def joins (e : Edge) (a b : ℕ) : Bool :=
  decide (e.1 = a) && decide (e.2.1 = b) || decide (e.1 = b) && decide (e.2.1 = a)

/-- An entry with distinct endpoints below `n`. -/
private def edgeOk (n : ℕ) (e : Edge) : Bool :=
  decide (e.1 < n) && decide (e.2.1 < n) && !decide (e.1 = e.2.1)

/-- Two tagged entries: the same endpoints come with the same tag, and the second entry is not the
first one reversed. -/
private def tagPairOk (e : Edge) (t : ℕ) (e' : Edge) (t' : ℕ) : Bool :=
  (!(decide (e'.1 = e.1) && decide (e'.2.1 = e.2.1)) || decide (t' = t)) &&
    !(decide (e'.1 = e.2.1) && decide (e'.2.1 = e.1))

/-- The tags: one per entry, every two tagged entries pass `tagPairOk`, and the tags are positive
and strictly increasing. -/
private def tagsOk (E : List Edge) (T : List ℕ) : Bool :=
  (decide (E.length = T.length) && (E.zip T).all fun p =>
      decide (E.length = T.length) && (E.zip T).all fun q => tagPairOk p.1 p.2 q.1 q.2) &&
    (T.all (fun t => decide (0 < t)) && decide (T.IsChain (· < ·)))

/-- The step from the record `p` to the next record `q`: a larger vertex, a parent edge in the edge
list that joins `q` to a record of smaller depth, and a running weight equal to that of `p` plus the
weight of the parent edge. -/
private def stepOk (E : List Edge) (R : List Rec) (p q : Rec) : Bool :=
  decide (p.1 < q.1) && decide (q.2.2.1 < E.length) &&
    decide (p.2.2.2 + (edgeAt E q.2.2.1).2.2 = q.2.2.2) &&
    R.any fun u => decide (u.2.1 < q.2.1) && joins (edgeAt E q.2.2.1) u.1 q.1

/-- A record with its vertex below `n` and its running weight at most `K`. -/
private def recOk (n K : ℕ) (r : Rec) : Bool :=
  decide (r.1 < n) && decide (r.2.2.2 ≤ K)

/-- The check of a certificate against a decoded instance. -/
private def check (i : BoundedDiameterSpanningTreeInstance) (c : Certificate) : Bool :=
  (decide (0 < i.2.2.1) && decide (i.2.2.1 ≤ i.1) && decide (0 < i.2.2.2) &&
      i.2.1.all (edgeOk i.1)) &&
    tagsOk i.2.1 c.1 &&
    (decide (i.2.2.1 ≤ c.2.length) && c.2.all (recOk i.1 i.2.2.2) &&
      decide (c.2.IsChain fun p q => stepOk i.2.1 c.2 p q = true))

/-! ### Soundness -/

private theorem joins_iff {e : Edge} {a b : ℕ} :
    joins e a b = true ↔ s(e.1, e.2.1) = s(a, b) := by
  simp [joins]

private theorem tagPairOk_iff {e e' : Edge} {t t' : ℕ} :
    tagPairOk e t e' t' = true ↔
      ((e'.1 = e.1 ∧ e'.2.1 = e.2.1) → t' = t) ∧ ¬(e'.1 = e.2.1 ∧ e'.2.1 = e.1) := by
  simp only [tagPairOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq]
  tauto

private theorem mem_zip_getElem {E : List Edge} {T : List ℕ} (hlen : E.length = T.length) (a : ℕ)
    (ha : a < E.length) : (E[a], T[a]'(hlen ▸ ha)) ∈ E.zip T := by
  have ha' : a < (E.zip T).length := by simp [ha, ← hlen]
  have := List.getElem_mem ha'
  rwa [List.getElem_zip] at this

/-- Tags that separate entries with distinct endpoints make the endpoint list duplicate-free. -/
private theorem nodup_of_tags {E : List Edge} {T : List ℕ} (hlen : E.length = T.length)
    (htag : ∀ p ∈ E.zip T, ∀ q ∈ E.zip T, tagPairOk p.1 p.2 q.1 q.2 = true)
    (hT : T.Pairwise (· < ·)) : (E.map fun e => (e.1, e.2.1)).Nodup := by
  refine List.pairwise_iff_getElem.mpr fun a b ha hb hab heq => ?_
  simp only [List.length_map] at ha hb
  simp only [List.getElem_map, Prod.mk.injEq] at heq
  have h := (tagPairOk_iff.mp (htag _ (mem_zip_getElem hlen a ha) _
    (mem_zip_getElem hlen b hb))).1 ⟨heq.1.symm, heq.2.symm⟩
  have hlt := List.pairwise_iff_getElem.mp hT a b (hlen ▸ ha) (hlen ▸ hb) hab
  omega

/-- A passing check makes the instance well formed. -/
private theorem wellFormed_of_check {i : BoundedDiameterSpanningTreeInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i := by
  obtain ⟨n, E, k, K⟩ := i
  obtain ⟨T, R⟩ := c
  simp only [check, tagsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hk, hkn⟩, hK⟩, hE⟩, ⟨hlen, htag⟩, -, hT⟩, -⟩ := h
  have htag' : ∀ p ∈ E.zip T, ∀ q ∈ E.zip T, tagPairOk p.1 p.2 q.1 q.2 = true :=
    fun p hp q hq => ((htag p hp).2 q hq)
  refine ⟨⟨nodup_of_tags hlen htag' (List.IsChain.pairwise hT), fun e he => ?_⟩, hk, hkn, hK⟩
  simp only [endpoints, List.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp he₀
  simp only [edgeOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at hE
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hE _ he₀
  refine ⟨h₁, h₂, h₃, fun hrev => ?_⟩
  simp only [endpoints, List.mem_map, Prod.mk.injEq] at hrev
  obtain ⟨e', he', h₁', h₂'⟩ := hrev
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp he'
  exact (tagPairOk_iff.mp (htag' _ (mem_zip_getElem hlen a ha) _
    (mem_zip_getElem hlen b hb))).2 ⟨h₁', h₂'⟩

/-- The parent edge of a record, as an unordered pair of numbers. -/
private def parentEdge (E : List Edge) (q : Rec) : Sym2 ℕ :=
  s((edgeAt E q.2.2.1).1, (edgeAt E q.2.2.1).2.1)

/-- The weight of an unordered pair of numbers: the weight of the first entry with those endpoints,
and `0` when there is none. -/
private def pairWeight (E : List Edge) (t : Sym2 ℕ) : ℕ :=
  ((E.find? fun e => t = s(e.1, e.2.1)).map fun e => e.2.2).getD 0

/-- In a well-formed instance, the weight of the endpoints of an entry is the weight of that
entry. -/
private theorem pairWeight_eq {n k K : ℕ} {E : List Edge} (hwf : WellFormed (n, E, k, K))
    {e : Edge} (he : e ∈ E) : pairWeight E s(e.1, e.2.1) = e.2.2 := by
  obtain ⟨⟨hnd, hends⟩, -⟩ := hwf
  unfold pairWeight
  cases hf : E.find? (fun e' => decide (s(e.1, e.2.1) = s(e'.1, e'.2.1))) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (hf e he) (by simp)
  | some e₀ =>
    have h₀ := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq, Sym2.eq_iff] at h₀
    rcases h₀ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have : e₀ = e := List.inj_on_of_nodup_map hnd hm he (by simp [h₁, h₂])
      simp [this]
    · have hmem : (e.1, e.2.1) ∈ endpoints (n, E, k, K) := List.mem_map.mpr ⟨e, he, rfl⟩
      exact absurd (List.mem_map.mpr ⟨e₀, hm, by simp [h₁, h₂]⟩) (hends _ hmem).2.2.2

private theorem graph_adj_of_mem {n k K : ℕ} {E : List Edge} {e : Edge} (he : e ∈ E)
    (hne : e.1 ≠ e.2.1) {x y : Fin n} (hxy : s(x.val, y.val) = s(e.1, e.2.1)) :
    (Graph (n, E, k, K)).Adj x y := by
  change (SimpleGraph.fromRel _).Adj x y
  rw [SimpleGraph.fromRel_adj]
  have hm : (e.1, e.2.1) ∈ endpoints (n, E, k, K) := List.mem_map.mpr ⟨e, he, rfl⟩
  rcases Sym2.eq_iff.mp hxy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨fun h => hne (by rw [← h₁, ← h₂, h]), Or.inl (by rw [h₁, h₂]; exact hm)⟩
  · exact ⟨fun h => hne (by rw [← h₁, ← h₂, h]), Or.inr (by rw [h₁, h₂]; exact hm)⟩

/-- In a chain, each element after the first follows some element of the list. -/
private theorem exists_step {α : Type} {P : α → α → Prop} {a : α} {l : List α}
    (h : (a :: l).IsChain P) {q : α} (hq : q ∈ l) : ∃ p ∈ a :: l, P p q := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hq
  have := List.isChain_iff_getElem.mp h t (by simp; omega)
  exact ⟨(a :: l)[t]'(by simp; omega), List.getElem_mem _, by simpa using this⟩

/-- Running weights that grow by at least `w` at each step bound the sum of `w` over the records
after the first. -/
private theorem chain_sum (w : Rec → ℕ) : ∀ (a : Rec) (l : List Rec),
    (a :: l).IsChain (fun p q => p.2.2.2 + w q ≤ q.2.2.2) →
      ∃ r ∈ a :: l, a.2.2.2 + (l.map w).sum ≤ r.2.2.2
  | a, [], _ => ⟨a, List.mem_cons_self .., by simp⟩
  | a, b :: l, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨r, hr, hle⟩ := chain_sum w b l h.2
    refine ⟨r, List.mem_cons_of_mem a hr, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    have := h.1
    omega

/-- **Soundness.** A passing certificate gives a well-formed instance with a subtree of at least `k`
vertices and weight at most `K`: the vertices of the records, joined by their parent edges. -/
private theorem check_sound {i : BoundedDiameterSpanningTreeInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ KSpanningTreeFeasible i := by
  have hwf := wellFormed_of_check h
  refine ⟨hwf, ?_⟩
  obtain ⟨n, E, k, K⟩ := i
  obtain ⟨T, R⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨-, hE⟩, -⟩, ⟨hkR, hrec⟩, hchain⟩ := h
  have hE' : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n ∧ e.1 ≠ e.2.1 := by
    intro e he
    have := hE e he
    simp only [edgeOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hrec' : ∀ r ∈ R, r.1 < n ∧ r.2.2.2 ≤ K := by
    intro r hr
    have := hrec r hr
    simp only [recOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have hR : R ≠ [] := by
    rintro rfl
    simp only [List.length_nil, Nat.le_zero] at hkR
    exact absurd hkR (Nat.pos_iff_ne_zero.mp hwf.2.1)
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hR
  -- The facts the chain gives.
  have hfst : ((a :: l).map Prod.fst).Pairwise (· < ·) := by
    refine List.IsChain.pairwise ?_
    rw [List.isChain_map]
    refine hchain.imp fun p q hpq => ?_
    simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at hpq
    exact hpq.1.1.1
  have hnodupV : ((a :: l).map Prod.fst).Nodup := hfst.imp ne_of_lt
  have huniq : ∀ u ∈ a :: l, ∀ q ∈ a :: l, u.1 = q.1 → u = q :=
    fun u hu q hq h => List.inj_on_of_nodup_map hnodupV hu hq h
  have hlnd : l.Nodup := (List.Nodup.of_map _ hnodupV).of_cons
  have hpar : ∀ q ∈ l, edgeAt E q.2.2.1 ∈ E ∧
      ∃ u ∈ a :: l, u.2.1 < q.2.1 ∧ parentEdge E q = s(u.1, q.1) := by
    intro q hq
    obtain ⟨p, -, hpq⟩ := exists_step hchain hq
    simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hpq
    obtain ⟨⟨⟨-, hj⟩, -⟩, u, hu, hdu, hjoin⟩ := hpq
    refine ⟨?_, u, hu, hdu, joins_iff.mp hjoin⟩
    rw [edgeAt, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  have hsum : (a :: l).IsChain fun p q => p.2.2.2 + (edgeAt E q.2.2.1).2.2 ≤ q.2.2.2 := by
    refine hchain.imp fun p q hpq => ?_
    simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at hpq
    exact hpq.1.2.le
  have hinj : ∀ q ∈ l, ∀ q' ∈ l, parentEdge E q = parentEdge E q' → q = q' := by
    intro q hq q' hq' heq
    obtain ⟨-, u, hu, hdu, hpe⟩ := hpar q hq
    obtain ⟨-, u', hu', hdu', hpe'⟩ := hpar q' hq'
    rw [hpe, hpe'] at heq
    rcases Sym2.eq_iff.mp heq with ⟨-, h₂⟩ | ⟨h₁, h₂⟩
    · exact huniq q (List.mem_cons_of_mem a hq) q' (List.mem_cons_of_mem a hq') h₂
    · have e₁ := huniq u hu q' (List.mem_cons_of_mem a hq') h₁
      have e₂ := huniq q (List.mem_cons_of_mem a hq) u' hu' h₂
      subst e₁ e₂
      omega
  have hPSnd : (l.map (parentEdge E)).Nodup := List.Nodup.map_on hinj hlnd
  -- The subgraph: the vertices of the records, joined by their parent edges.
  let T' : (Graph (n, E, k, K)).Subgraph :=
    { verts := {x | x.val ∈ (a :: l).map Prod.fst}
      Adj := fun x y => (Graph (n, E, k, K)).Adj x y ∧ s(x.val, y.val) ∈ l.map (parentEdge E)
      adj_sub := fun h => h.1
      edge_vert := by
        intro x y hxy
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hxy.2
        obtain ⟨-, u, hu, -, hpe⟩ := hpar q hq
        have hx : x.val ∈ s(u.1, q.1) := by
          rw [← hpe, hqe]
          exact Sym2.mem_mk_left _ _
        change x.val ∈ (a :: l).map Prod.fst
        rcases Sym2.mem_iff.mp hx with h | h
        · exact List.mem_map.mpr ⟨u, hu, h.symm⟩
        · exact List.mem_map.mpr ⟨q, List.mem_cons_of_mem a hq, h.symm⟩
      symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩ }
  have himage : Sym2.map Fin.val '' T'.edgeSet = ↑(l.map (parentEdge E)).toFinset := by
    ext t
    simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨e, he, rfl⟩
      revert he
      refine Sym2.ind (fun x y => ?_) e
      intro he
      rw [SimpleGraph.Subgraph.mem_edgeSet] at he
      simpa using he.2
    · intro ht
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
      obtain ⟨hej, -⟩ := hpar q hq
      obtain ⟨h₁, h₂, hne⟩ := hE' _ hej
      refine ⟨s(⟨_, h₁⟩, ⟨_, h₂⟩), ?_, by simp [parentEdge]⟩
      rw [SimpleGraph.Subgraph.mem_edgeSet]
      exact ⟨graph_adj_of_mem hej hne rfl, List.mem_map_of_mem hq⟩
  have hverts : Nat.card T'.verts = (a :: l).length := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ Fin.val_injective]
    have : Fin.val '' T'.verts = ↑((a :: l).map Prod.fst).toFinset := by
      ext m
      simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hm
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        exact ⟨⟨q.1, (hrec' q hq).1⟩, hm, rfl⟩
    rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodupV, List.length_map]
  have hedges : Nat.card T'.coe.edgeSet = l.length := by
    rw [Nat.card_coe_set_eq,
      ← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      SimpleGraph.Subgraph.image_coe_edgeSet_coe,
      ← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective), himage,
      Set.ncard_coe_finset, List.toFinset_card_of_nodup hPSnd, List.length_map]
  -- Every vertex reaches the root along parent edges.
  have ha : a.1 < n := (hrec' a List.mem_cons_self).1
  let root : T'.verts := ⟨⟨a.1, ha⟩, List.mem_map.mpr ⟨a, List.mem_cons_self, rfl⟩⟩
  have hreach : ∀ (D : ℕ) (q : Rec), q ∈ a :: l → q.2.1 = D → ∀ x : T'.verts,
      x.1.val = q.1 → T'.coe.Reachable x root := by
    intro D
    induction D using Nat.strong_induction_on with
    | _ D ih =>
      intro q hq hD x hx
      by_cases hqa : q = a
      · subst hqa
        have : x = root := Subtype.ext (Fin.ext hx)
        rw [this]
      · have hql : q ∈ l := (List.mem_cons.mp hq).resolve_left hqa
        obtain ⟨hej, u, hu, hdu, hpe⟩ := hpar q hql
        let y : T'.verts := ⟨⟨u.1, (hrec' u hu).1⟩, List.mem_map.mpr ⟨u, hu, rfl⟩⟩
        have hxy : s(x.1.val, y.1.val) = parentEdge E q := by
          rw [hpe, hx, Sym2.eq_swap]
        have hadj : T'.coe.Adj x y := by
          rw [SimpleGraph.Subgraph.coe_adj]
          exact ⟨graph_adj_of_mem hej (hE' _ hej).2.2 hxy,
            by rw [hxy]; exact List.mem_map_of_mem hql⟩
        exact hadj.reachable.trans (ih u.2.1 (hD ▸ hdu) u hu rfl y rfl)
  have hconn : T'.coe.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun x y => ?_, ⟨root⟩⟩
    have hx : ∀ z : T'.verts, T'.coe.Reachable z root := by
      intro z
      obtain ⟨q, hq, hqz⟩ := List.mem_map.mp z.2
      exact hreach q.2.1 q hq rfl z hqz.symm
    exact (hx x).trans (hx y).symm
  have htree : T'.coe.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    exact ⟨hconn, by rw [hedges, hverts, List.length_cons]⟩
  -- The weight of the subgraph is the sum of the weights of the parent edges.
  have hweight : ∑ᶠ e ∈ T'.edgeSet, weight (n, E, k, K) e ≤ K := by
    have hw : ∀ e : Sym2 (Fin n), weight (n, E, k, K) e = pairWeight E (Sym2.map Fin.val e) :=
      fun e => rfl
    simp only [hw]
    rw [← finsum_mem_image (f := pairWeight E) (g := Sym2.map Fin.val)
      (Sym2.map.injective Fin.val_injective).injOn, himage, finsum_mem_coe_finset,
      List.sum_toFinset _ hPSnd, List.map_map]
    have hq : ∀ q ∈ l, (pairWeight E ∘ parentEdge E) q = (edgeAt E q.2.2.1).2.2 :=
      fun q hq => pairWeight_eq hwf (hpar q hq).1
    rw [List.map_congr_left hq]
    obtain ⟨r, hr, hle⟩ := chain_sum (fun q => (edgeAt E q.2.2.1).2.2) a l hsum
    have := (hrec' r hr).2
    omega
  refine ⟨T', htree, ?_, hweight⟩
  change k ≤ T'.verts.ncard
  rw [← Nat.card_coe_set_eq, hverts]
  simp only [List.length_cons] at hkR ⊢
  omega

/-! ### Completeness -/

private theorem scanl_le_sum (ws : List ℕ) (i : ℕ) (h : i < (List.scanl (· + ·) 0 ws).length) :
    (List.scanl (· + ·) 0 ws)[i] ≤ ws.sum := by
  rw [List.getElem_scanl, ← List.sum_eq_foldl_nat]
  exact (List.take_sublist i ws).sum_le_sum fun _ _ => Nat.zero_le _

private theorem mem_zip_tags {E : List Edge} {p : Edge × ℕ}
    (hp : p ∈ E.zip ((List.range E.length).map (· + 1))) :
    ∃ (a : ℕ) (ha : a < E.length), p = (E[a], a + 1) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hp
  have ha' : a < E.length := by simp at ha; omega
  exact ⟨a, ha', by simp [List.getElem_zip]⟩

/-- **Completeness.** A well-formed instance with a subtree of at least `k` vertices and weight at
most `K` passes the certificate that tags the entries `1, 2, …` and lists the vertices of the
subtree in increasing order, rooted at the least one, with their distances to the root as depths.
Its tags are at most the length `m` of the edge list, it has at most `m + 1` records, and each
record has its vertex below `n`, its depth and index at most `m` and its running weight at most
`K`. -/
private theorem check_complete {n k K : ℕ} {E : List Edge} (hwf : WellFormed (n, E, k, K))
    (hf : KSpanningTreeFeasible (n, E, k, K)) :
    ∃ c : Certificate, check (n, E, k, K) c = true ∧ c.1.length = E.length ∧
      (∀ t ∈ c.1, t ≤ E.length) ∧ c.2.length ≤ E.length + 1 ∧
      ∀ r ∈ c.2, r.1 < n ∧ r.2.1 ≤ E.length ∧ r.2.2.1 ≤ E.length ∧ r.2.2.2 ≤ K := by
  classical
  obtain ⟨T, htree, hkT, hwt⟩ := hf
  obtain ⟨⟨hnd, hends⟩, hk, hkn, hK⟩ := hwf
  -- The vertices of `T`, in increasing order.
  set S : Finset (Fin n) := Finset.univ.filter (· ∈ T.verts) with hS
  have hTS : T.verts = ↑S := by
    ext x
    simp [hS]
  have hsorted : (S.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  have hVSnd : (S.sort (· ≤ ·)).Nodup := (Finset.sortedLT_sort S).nodup
  have hmemVS : ∀ x, x ∈ S.sort (· ≤ ·) ↔ x ∈ T.verts := fun x => by
    rw [Finset.mem_sort, hTS, Finset.mem_coe]
  have hlenVS : (S.sort (· ≤ ·)).length = T.verts.ncard := by
    rw [Finset.length_sort, hTS, Set.ncard_coe_finset]
  have hne : S.sort (· ≤ ·) ≠ [] := by
    obtain ⟨x⟩ := htree.connected.nonempty
    intro h
    have := (hmemVS x.1).mpr x.2
    rw [h] at this
    exact List.not_mem_nil this
  obtain ⟨r, rest, hVSeq⟩ := List.exists_cons_of_ne_nil hne
  rw [hVSeq] at hsorted hVSnd hmemVS hlenVS
  have hr : r ∈ T.verts := (hmemVS r).mp List.mem_cons_self
  have hrest : ∀ x ∈ rest, x ∈ T.verts ∧ x ≠ r := fun x hx =>
    ⟨(hmemVS x).mp (List.mem_cons_of_mem r hx),
      fun h => (List.nodup_cons.mp hVSnd).1 (h ▸ hx)⟩
  have hrestnd : rest.Nodup := (List.nodup_cons.mp hVSnd).2
  let root : T.verts := ⟨r, hr⟩
  -- Depths: distances to the root in `T`.
  let d : Fin n → ℕ := fun x => if hx : x ∈ T.verts then T.coe.dist root ⟨x, hx⟩ else 0
  have hd : ∀ y : T.verts, d y.1 = T.coe.dist root y := fun y => by simp [d, y.2]
  have hdlt : ∀ x ∈ T.verts, d x < T.verts.ncard := by
    intro x hx
    obtain ⟨p, hp, hlen⟩ := (htree.connected.preconnected root ⟨x, hx⟩).exists_path_of_dist
    have h := hp.length_lt
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
    rw [hd ⟨x, hx⟩, ← hlen]
    exact h
  -- Parents: a neighbour one step closer to the root, with an entry for the edge.
  have hpar : ∀ x ∈ T.verts, x ≠ r → ∃ (y : Fin n) (j : ℕ), y ∈ T.verts ∧ j < E.length ∧
      d y < d x ∧ s((edgeAt E j).1, (edgeAt E j).2.1) = s(y.val, x.val) ∧ T.Adj x y := by
    intro x hx hxr
    obtain ⟨y, hadjc, hdist⟩ := SimpleGraph.exists_parent htree.connected (s := root)
      (v := ⟨x, hx⟩) fun h => hxr (congrArg Subtype.val h)
    rw [SimpleGraph.Subgraph.coe_adj] at hadjc
    have hadj : T.Adj x y.1 := hadjc
    have h₁ : d x = T.coe.dist root ⟨x, hx⟩ := hd ⟨x, hx⟩
    have h₂ : d y.1 = T.coe.dist root y := hd y
    have hG := T.adj_sub hadj
    change (SimpleGraph.fromRel _).Adj x y.1 at hG
    rw [SimpleGraph.fromRel_adj] at hG
    have hj : ∃ j, j < E.length ∧
        s((edgeAt E j).1, (edgeAt E j).2.1) = s(y.1.val, x.val) := by
      rcases hG.2 with hm | hm
      · obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
        refine ⟨j, hj, ?_⟩
        rw [edgeAt, List.getD_eq_getElem _ _ hj]
        simp only [Prod.mk.injEq] at heq
        rw [heq.1, heq.2, Sym2.eq_swap]
      · obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
        refine ⟨j, hj, ?_⟩
        rw [edgeAt, List.getD_eq_getElem _ _ hj]
        simp only [Prod.mk.injEq] at heq
        rw [heq.1, heq.2]
    obtain ⟨j, hj, hjeq⟩ := hj
    exact ⟨y.1, j, y.2, hj, by omega, hjeq, hadj⟩
  have : Nonempty (Fin n) := ⟨r⟩
  choose! par jx hparspec using hpar
  -- Parent edges of distinct non-root vertices are distinct.
  have hinj : ∀ x ∈ rest, ∀ x' ∈ rest,
      s((par x).val, x.val) = s((par x').val, x'.val) → x = x' := by
    intro x hx x' hx' heq
    obtain ⟨-, -, hdx, -, -⟩ := hparspec x (hrest x hx).1 (hrest x hx).2
    obtain ⟨-, -, hdx', -, -⟩ := hparspec x' (hrest x' hx').1 (hrest x' hx').2
    rcases Sym2.eq_iff.mp heq with ⟨-, h₂⟩ | ⟨h₁, h₂⟩
    · exact Fin.ext h₂
    · have e₁ : par x = x' := Fin.ext h₁
      have e₂ : x = par x' := Fin.ext h₂
      rw [e₁] at hdx
      rw [← e₂] at hdx'
      omega
  have hjinj : ∀ x ∈ rest, ∀ x' ∈ rest, jx x = jx x' → x = x' := by
    intro x hx x' hx' heq
    obtain ⟨-, -, -, hex, -⟩ := hparspec x (hrest x hx).1 (hrest x hx).2
    obtain ⟨-, -, -, hex', -⟩ := hparspec x' (hrest x' hx').1 (hrest x' hx').2
    rw [heq] at hex
    exact hinj x hx x' hx' (hex.symm.trans hex')
  have hrestlen : rest.length ≤ E.length := by
    have hnd' : (rest.map jx).Nodup := List.Nodup.map_on hjinj hrestnd
    rw [← List.length_map (f := jx), ← List.toFinset_card_of_nodup hnd']
    calc (rest.map jx).toFinset.card ≤ (Finset.range E.length).card := by
          refine Finset.card_le_card fun j hj => ?_
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
          exact Finset.mem_range.mpr (hparspec x (hrest x hx).1 (hrest x hx).2).2.1
      _ = E.length := Finset.card_range _
  -- The weight of the parent edges is at most the weight of `T`.
  let w : Fin n → ℕ := fun x => (edgeAt E (jx x)).2.2
  have hwsum : (rest.map w).sum ≤ K := by
    have hw : ∀ x ∈ rest, w x = weight (n, E, k, K) s(par x, x) := by
      intro x hx
      obtain ⟨-, hj, -, hex, -⟩ := hparspec x (hrest x hx).1 (hrest x hx).2
      have hmem : edgeAt E (jx x) ∈ E := by
        rw [edgeAt, List.getD_eq_getElem _ _ hj]
        exact List.getElem_mem hj
      change (edgeAt E (jx x)).2.2 = pairWeight E (Sym2.map Fin.val s(par x, x))
      rw [Sym2.map_mk, ← hex, pairWeight_eq ⟨⟨hnd, hends⟩, hk, hkn, hK⟩ hmem]
    have hpe : ∀ x ∈ rest, ∀ x' ∈ rest, s(par x, x) = s(par x', x') → x = x' := by
      intro x hx x' hx' heq
      refine hinj x hx x' hx' ?_
      have := congrArg (Sym2.map Fin.val) heq
      simpa only [Sym2.map_mk] using this
    have hnd' : (rest.map fun x => s(par x, x)).Nodup := List.Nodup.map_on hpe hrestnd
    have hfin : T.edgeSet.Finite := Set.toFinite _
    have hmap : (rest.map fun x => weight (n, E, k, K) s(par x, x)) =
        (rest.map fun x => s(par x, x)).map (weight (n, E, k, K)) := by
      rw [List.map_map]
      rfl
    rw [List.map_congr_left hw, hmap, ← List.sum_toFinset _ hnd']
    calc ∑ e ∈ (rest.map fun x => s(par x, x)).toFinset, weight (n, E, k, K) e
        ≤ ∑ e ∈ hfin.toFinset, weight (n, E, k, K) e := by
          refine Finset.sum_le_sum_of_subset fun e he => ?_
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
          rw [Set.Finite.mem_toFinset, Sym2.eq_swap, SimpleGraph.Subgraph.mem_edgeSet]
          exact (hparspec x (hrest x hx).1 (hrest x hx).2).2.2.2.2
      _ = ∑ᶠ e ∈ T.edgeSet, weight (n, E, k, K) e :=
          (finsum_mem_eq_finite_toFinset_sum _ hfin).symm
      _ ≤ K := hwt
  -- The certificate.
  let jx' : Fin n → ℕ := fun x => if x = r then 0 else jx x
  let ws : List ℕ := rest.map w
  let R : List Rec := List.zipWith (fun x s => (x.val, d x, jx' x, s)) (r :: rest)
    (List.scanl (· + ·) 0 ws)
  let tags : List ℕ := (List.range E.length).map (· + 1)
  have hRlen : R.length = rest.length + 1 := by simp [R, ws]
  have hRget : ∀ (t : ℕ) (ht : t < R.length),
      R[t] = (((r :: rest)[t]'(by simp [R, ws] at ht ⊢; omega)).val,
      d ((r :: rest)[t]'(by simp [R, ws] at ht ⊢; omega)),
      jx' ((r :: rest)[t]'(by simp [R, ws] at ht ⊢; omega)),
      (List.scanl (· + ·) 0 ws)[t]'(by simp [R, ws] at ht ⊢; omega)) := by
    intro t ht
    simp [R, List.getElem_zipWith]
  have hRmem : ∀ q ∈ R, ∃ x ∈ r :: rest, ∃ (t : ℕ) (ht : t < (List.scanl (· + ·) 0 ws).length),
      q = (x.val, d x, jx' x, (List.scanl (· + ·) 0 ws)[t]) := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [hRget t ht]
    exact ⟨_, List.getElem_mem _, t, _, rfl⟩
  refine ⟨(tags, R), ?_, by simp [tags], ?_, by rw [hRlen]; omega, ?_⟩
  · simp only [check, tagsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨hk, hkn⟩, hK⟩, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro e he
      have h := hends (e.1, e.2.1) (List.mem_map.mpr ⟨e, he, rfl⟩)
      simp only [edgeOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      exact ⟨⟨h.1, h.2.1⟩, h.2.2.1⟩
    · simp [tags]
    · intro p hp
      refine ⟨by simp [tags], fun q hq => ?_⟩
      obtain ⟨a, ha, rfl⟩ := mem_zip_tags hp
      obtain ⟨b, hb, rfl⟩ := mem_zip_tags hq
      rw [tagPairOk_iff]
      constructor
      · rintro ⟨h₁, h₂⟩
        dsimp only at h₁ h₂
        have heq : (endpoints (n, E, k, K))[b]'(by simp [endpoints]; omega) =
            (endpoints (n, E, k, K))[a]'(by simp [endpoints]; omega) := by
          simp [endpoints, h₁, h₂]
        have := (List.Nodup.getElem_inj_iff hnd).mp heq
        omega
      · rintro ⟨h₁, h₂⟩
        dsimp only at h₁ h₂
        have hm := hends (E[a].1, E[a].2.1) (List.mem_map.mpr ⟨E[a], List.getElem_mem ha, rfl⟩)
        exact hm.2.2.2 (List.mem_map.mpr ⟨E[b], List.getElem_mem hb, by simp [h₁, h₂]⟩)
    · intro t ht
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
      omega
    · rw [List.isChain_iff_getElem]
      intro t ht
      simp [tags]
    · rw [hRlen]
      simp only [List.length_cons] at hlenVS
      change k ≤ T.verts.ncard at hkT
      omega
    · intro q hq
      obtain ⟨x, -, t, ht, rfl⟩ := hRmem q hq
      simp only [recOk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨x.isLt, (scanl_le_sum ws t ht).trans hwsum⟩
    · rw [List.isChain_iff_getElem]
      intro t ht
      have ht' : t + 1 < (r :: rest).length := by rw [hRlen] at ht; simpa using ht
      rw [hRget t (by omega), hRget (t + 1) ht]
      have hx : (r :: rest)[t + 1] = rest[t]'(by simpa using ht') := List.getElem_cons_succ ..
      have hxm : rest[t]'(by simpa using ht') ∈ rest := List.getElem_mem _
      obtain ⟨hxT, hxr⟩ := hrest _ hxm
      obtain ⟨hpT, hj, hdp, hpe, -⟩ := hparspec _ hxT hxr
      have hjx : jx' (rest[t]'(by simpa using ht')) = jx (rest[t]'(by simpa using ht')) := by
        simp [jx', hxr]
      simp only [hx, hjx, stepOk, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
      refine ⟨⟨⟨?_, hj⟩, ?_⟩, ?_⟩
      · have := List.pairwise_iff_getElem.mp hsorted t (t + 1) (by omega) ht' (by omega)
        rw [hx] at this
        exact this
      · rw [List.getElem_succ_scanl]
        simp [ws, w]
      · obtain ⟨u, hu, hut⟩ := List.mem_iff_getElem.mp ((hmemVS _).mpr hpT)
        refine ⟨R[u]'(by rw [hRlen]; simpa using hu), List.getElem_mem _, ?_⟩
        rw [hRget u]
        simp only [hut]
        exact ⟨hdp, joins_iff.mpr hpe⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    simp only [List.mem_range] at ha
    omega
  · intro q hq
    obtain ⟨x, hx, t, ht, rfl⟩ := hRmem q hq
    have hxT : x ∈ T.verts := (hmemVS x).mp hx
    refine ⟨x.isLt, ?_, ?_, (scanl_le_sum ws t ht).trans hwsum⟩
    · change d x ≤ E.length
      have := hdlt x hxT
      rw [← hlenVS] at this
      simp only [List.length_cons] at this
      omega
    · change jx' x ≤ E.length
      simp only [jx']
      split_ifs with hxr
      · exact Nat.zero_le _
      · have hxr' : x ∈ rest := (List.mem_cons.mp hx).resolve_left hxr
        exact (hparspec x hxT hxr).2.1.le

/-! ### Polynomial-time tests on decoded instances -/

section Tests

variable {α : Type} [enc : BitstringEncoding α]

-- Both the tags and the records are checked at consecutive positions. A default for lookup
-- is immaterial: the test of the relation is guarded by the bound on the second position.
private theorem checks_chain {β : Type} [enc' : BitstringEncoding β] {l : α → List β}
    {P : α → β → β → Prop} (hl : Reads l) (d : β)
    (h : ∀ {p q : α × ℕ → β}, Reads p → Reads q → Checks (fun z => P z.1 (p z) (q z))) :
    Checks (fun x => (l x).IsChain (P x)) := by
  have i : Reads (fun z : α × ℕ => z.2) := Reads.self.snd
  have j : Reads (fun z : α × ℕ => z.2 + 1) := Decoded.Reads.add i (Reads.const 1)
  have step := Checks.imp (Decoded.Reads.ltLen j hl.lift)
    (h (Decoded.Reads.getD hl.lift i d) (Decoded.Reads.getD hl.lift j d))
  refine MultipleDepotVehicleScheduling.Test.congr
    (MultipleDepotVehicleScheduling.Calc.forIndices hl (P := fun x k => k + 1 < (l x).length →
      P x ((l x).getD k d) ((l x).getD (k + 1) d)) step) fun x => ?_
  rw [List.isChain_iff_getElem]
  constructor
  · intro hall k hk
    have hk' : k < (l x).length := by omega
    simpa only [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hk] using hall k hk' hk
  · intro hall k hk hk'
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk']
    exact hall k hk'

private theorem checks_tags {E : α → List Edge} {T : α → List ℕ} (he : Reads E) (ht : Reads T) :
    Checks (fun x => tagsOk (E x) (T x) = true) := by
  -- Each simultaneous traversal checks equality of the lengths as well as the zipped entries.
  have pairs : Checks (fun x => List.Forall₂ (fun e t => List.Forall₂
      (fun f u => tagPairOk e t f u = true) (E x) (T x)) (E x) (T x)) := by
    apply BusRouting.Reads.zip he ht
    apply BusRouting.Reads.zip he.lift ht.lift
    have z : Reads (fun x : (α × Edge × ℕ) × Edge × ℕ => x) := Reads.self
    have e := z.fst.snd.fst
    have f := z.snd.fst
    simp only [tagPairOk_iff]
    exact (((Checks.eq f.fst e.fst).and (Checks.eq f.snd.fst e.snd.fst)).imp
      (Checks.eq z.snd.snd z.fst.snd.snd)).and
      ((Checks.eq f.fst e.snd.fst).and (Checks.eq f.snd.fst e.fst)).not
  simp only [tagsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  apply Checks.and
  · simpa only [List.forall₂_iff_zip, Prod.forall] using pairs
  apply Checks.and
  · apply Checks.all ht
    exact Checks.lt (Reads.const 0) Reads.self.snd
  · exact checks_chain ht 0 fun hp hq => Checks.lt hp hq

private theorem checks_step {E : α → List Edge} {R : α → List Rec} {p q : α → Rec}
    (he : Reads E) (hr : Reads R) (hp : Reads p) (hq : Reads q) :
    Checks (fun x => stepOk (E x) (R x) (p x) (q x) = true) := by
  have e : Reads (fun x => edgeAt (E x) (q x).2.2.1) :=
    Decoded.Reads.getD he hq.snd.snd.fst (0, 0, 0)
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, joins, Bool.or_eq_true]
  apply Checks.and
  · exact ((Checks.lt hp.fst hq.fst).and (Decoded.Reads.ltLen hq.snd.snd.fst he)).and
      (Checks.eq (Decoded.Reads.add hp.snd.snd.snd e.snd.snd) hq.snd.snd.snd)
  apply Checks.any hr
  have u : Reads (fun z : α × Rec => z.2) := Reads.self.snd
  exact (Checks.lt u.snd.fst hq.snd.fst.lift).and
    (((Checks.eq e.fst.lift u.fst).and (Checks.eq e.snd.fst.lift hq.fst.lift)).or
      ((Checks.eq e.fst.lift hq.fst.lift).and (Checks.eq e.snd.fst.lift u.fst)))

end Tests

private theorem checkPoly : Checks (fun z : BoundedDiameterSpanningTreeInstance × Certificate =>
    check z.1 z.2 = true) := by
  have z : Reads (fun z : BoundedDiameterSpanningTreeInstance × Certificate => z) := Reads.self
  have n := z.fst.fst
  have e := z.fst.snd.fst
  have k := z.fst.snd.snd.fst
  have K := z.fst.snd.snd.snd
  have r := z.snd.snd
  simp only [check, edgeOk, recOk, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  apply Checks.and
  · apply Checks.and _ (checks_tags e z.snd.fst)
    apply Checks.and (((Checks.lt (Reads.const 0) k).and (Decoded.Reads.le k n)).and
      (Checks.lt (Reads.const 0) K))
    apply Checks.all e
    exact ((Checks.lt Reads.self.snd.fst n.lift).and (Checks.lt Reads.self.snd.snd.fst n.lift)).and
      (Checks.eq Reads.self.snd.fst Reads.self.snd.snd.fst).not
  apply Checks.and
  · apply Checks.and (Decoded.Reads.le k (MultipleDepotVehicleScheduling.Calc.length r))
    apply Checks.all r
    exact (Checks.lt Reads.self.snd.fst n.lift).and
      (Decoded.Reads.le Reads.self.snd.snd.snd.snd K.lift)
  · exact checks_chain r (0, 0, 0, 0) fun hp hq => checks_step e.lift r.lift hp hq

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of an instance, a certificate with one tag
for each entry of the edge list, each tag at most the length `m` of the edge list, and at most
`m + 1` records, each with its vertex below `n`, its depth and index at most `m` and its running
weight at most `K`, is at most `30 (|x| + 1)²` bits long. -/
private theorem length_certificate_le {x : List Bool} {n k K : ℕ} {E : List Edge}
    (hx : bitDecode x = some ((n, E, k, K) : BoundedDiameterSpanningTreeInstance))
    {c : Certificate} (hT : c.1.length = E.length) (hTb : ∀ t ∈ c.1, t ≤ E.length)
    (hR : c.2.length ≤ E.length + 1)
    (hRb : ∀ r ∈ c.2, r.1 < n ∧ r.2.1 ≤ E.length ∧ r.2.2.1 ≤ E.length ∧ r.2.2.2 ≤ K) :
    (bitEncode c).length ≤ 30 * (x.length + 1) ^ 2 := by
  obtain ⟨T, R⟩ := c
  dsimp only at hT hTb hR hRb
  obtain ⟨Np, r₁, rfl, hNp, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Ep, r₂, rfl, hEp, hr₂⟩ := decoded_pair_parts hr₁
  obtain ⟨kp, Kp, rfl, -, hKp⟩ := decoded_pair_parts hr₂
  have hm := decoded_list_length_le hEp
  have hsn : n.size ≤ Np.length + 1 := by
    simpa only [show decodeNat Np = n from Option.some.inj hNp] using size_decodeNat_le Np
  have hsK : K.size ≤ Kp.length + 1 := by
    simpa only [show decodeNat Kp = K from Option.some.inj hKp] using size_decodeNat_le Kp
  set X := 2 * Np.length + 1 + (2 * Ep.length + 1 + (2 * kp.length + 1 + Kp.length)) with hX
  have hmX : E.length ≤ X := by omega
  -- The tags.
  have htags : (bitEncode T).length ≤ X * (2 * X + 1) :=
    (list_nat_encode_length_le T X fun t ht => (size_le_self t).trans ((hTb t ht).trans hmX)).trans
      (Nat.mul_le_mul_right _ (hT.trans_le hmX))
  -- The records.
  have hrec : ∀ r ∈ R, (bitEncode r).length ≤ 7 * (X + 1) + 3 := by
    intro r hr
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hRb r hr
    have hv := (Nat.size_le_size h₁.le).trans hsn
    have hd := (size_le_self _).trans h₂
    have hj := (size_le_self _).trans h₃
    have hs := (Nat.size_le_size h₄).trans hsK
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hrecs : (bitEncode R).length ≤ (X + 1) * (2 * (7 * (X + 1) + 3) + 1) :=
    (length_bitEncode_list_le hrec).trans (Nat.mul_le_mul_right _ (by omega))
  simp only [length_bitEncode_prod, List.length_append, length_delimit]
  rw [← hX]
  nlinarith

/-- **K-SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem kSpanningTree_mem_NP :
    kSpanningTreeDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have he : PolyDecodable Edge := polyDecodable_prod hn hp
  have hi : PolyDecodable BoundedDiameterSpanningTreeInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list he) hp)
  have hc : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list hn)
    (polyDecodable_list (polyDecodable_prod hn he))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ KSpanningTreeFeasible i)
    (check := fun i c => check i c = true) hi hc (Polynomial.C 30 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ h => check_sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := BoundedDiameterSpanningTreeInstance) x <;>
      simp [kSpanningTreeDec, hx]
  · obtain ⟨n, E, k, K⟩ := i
    obtain ⟨c, h, hT, hTb, hR, hRb⟩ := check_complete hg.1 hg.2
    exact ⟨c, h, by simpa using length_certificate_le hx hT hTb hR hRb⟩

end MetaMathlibExt.Complexity.NPComplete.KSpanningTree
