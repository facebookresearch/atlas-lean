/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KSpanningTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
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
  depth, and a running weight at least the running weight before it plus the weight of its parent
  edge.

Vertices, `n`, `k` and weights are only compared and added, never enumerated, so the certificate
stays short when `n` or `K` is large: a tree has one vertex more than it has edges, so at most one
more than the entries of the edge list.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance and a subtree
  (the listed vertices with their parent edges: every vertex reaches the root along parent edges,
  and there is one edge fewer than vertices) with at least `k` vertices and weight at most `K`. A
  well-formed instance with such a subtree passes the certificate that tags the entries
  `1, 2, …`, roots the tree at its least vertex, and takes distances to the root as depths; on an
  encoding `x` it has at most `30 (|x| + 1)²` bits (`length_certificate_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`. The running weights are compared with sums by `polyAddLe`, a bit-serial addition
  and comparison private to this module.
* `kSpanningTree_mem_NP`: K-SPANNING TREE belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KSpanningTree

open BoundedDiameterSpanningTree (BoundedDiameterSpanningTreeInstance endpoints Graph weight)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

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
list that joins `q` to a record of smaller depth, and a running weight at least that of `p` plus the
weight of the parent edge. -/
private def stepOk (E : List Edge) (R : List Rec) (p q : Rec) : Bool :=
  decide (p.1 < q.1) && decide (q.2.2.1 < E.length) &&
    decide (p.2.2.2 + (edgeAt E q.2.2.1).2.2 ≤ q.2.2.2) &&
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
    exact hpq.1.2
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
  let d : Fin n → ℕ := fun x => if hx : x ∈ T.verts then T.coe.dist ⟨x, hx⟩ root else 0
  have hd : ∀ y : T.verts, d y.1 = T.coe.dist y root := fun y => by simp [d, y.2]
  have hdlt : ∀ x ∈ T.verts, d x < T.verts.ncard := by
    intro x hx
    obtain ⟨p, hp, hlen⟩ := (htree.connected.preconnected ⟨x, hx⟩ root).exists_path_of_dist
    have h := hp.length_lt
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
    rw [hd ⟨x, hx⟩, ← hlen]
    exact h
  -- Parents: the next vertex on a shortest walk to the root, with an entry for the edge.
  have hpar : ∀ x ∈ T.verts, x ≠ r → ∃ (y : Fin n) (j : ℕ), y ∈ T.verts ∧ j < E.length ∧
      d y < d x ∧ s((edgeAt E j).1, (edgeAt E j).2.1) = s(y.val, x.val) ∧ T.Adj x y := by
    intro x hx hxr
    obtain ⟨p, hp⟩ := (htree.connected.preconnected ⟨x, hx⟩ root).exists_walk_length_eq_dist
    have hnil : ¬ p.Nil :=
      SimpleGraph.Walk.not_nil_of_ne fun h => hxr (congrArg Subtype.val h)
    have hadj : T.Adj x p.snd.1 := SimpleGraph.Walk.adj_snd hnil
    have h₁ : d x = T.coe.dist ⟨x, hx⟩ root := hd ⟨x, hx⟩
    have h₂ : d p.snd.1 = T.coe.dist p.snd root := hd p.snd
    have h₃ := SimpleGraph.dist_le p.tail
    have h₄ := SimpleGraph.Walk.length_tail_add_one hnil
    have hG := T.adj_sub hadj
    change (SimpleGraph.fromRel _).Adj x p.snd.1 at hG
    rw [SimpleGraph.fromRel_adj] at hG
    have hj : ∃ j, j < E.length ∧
        s((edgeAt E j).1, (edgeAt E j).2.1) = s(p.snd.1.val, x.val) := by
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
    exact ⟨p.snd.1, j, p.snd.2, hj, by omega, hjeq, hadj⟩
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

/-! ### The check on raw bit strings -/

/-- `edgeOk`, read on `delimit N ++ e`. -/
private def edgeOkRaw (N e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat N) &&
    decide (decodeNat (firstFrame (afterFrame e)) < decodeNat N) &&
    !decide (decodeNat (firstFrame e) = decodeNat (firstFrame (afterFrame e)))

/-- `tagPairOk`, read on the context `c = delimit e ++ t` and the tagged entry `(e', t')`. -/
private def tagPairRaw (c e' t' : List Bool) : Bool :=
  (!(decide (decodeNat (firstFrame e') = decodeNat (firstFrame (firstFrame c))) &&
        decide (decodeNat (firstFrame (afterFrame e')) =
          decodeNat (firstFrame (afterFrame (firstFrame c))))) ||
      decide (decodeNat t' = decodeNat (afterFrame c))) &&
    !(decide (decodeNat (firstFrame e') = decodeNat (firstFrame (afterFrame (firstFrame c)))) &&
      decide (decodeNat (firstFrame (afterFrame e')) = decodeNat (firstFrame (firstFrame c))))

/-- The tagged entry `(e, t)` against every tagged entry, read on the context
`c = delimit E ++ T`. -/
private def tagRowRaw (c e t : List Bool) : Bool :=
  all2 tagPairRaw (delimit e ++ t) (firstFrame c) (afterFrame c)

/-- A positive binary natural, read on `delimit c ++ p`. -/
private def posRaw (_c p : List Bool) : Bool :=
  !p.isEmpty

/-- The tag `a` is below the tag `b`, or `b` is the end marker `[]`. -/
private def tagLtRaw (_c a b : List Bool) : Bool :=
  b.isEmpty || decide (decodeNat a < decodeNat b)

/-- `tagsOk`, read on the raw edge list `E` and the raw tags `T`. -/
private def tagsOkRaw (E T : List Bool) : Bool :=
  all2 tagRowRaw (delimit E ++ T) E T &&
    (allF posRaw [] T && (T.isEmpty || all2 tagLtRaw [] T (afterFrame T ++ delimit [])))

/-- `joins`, read on a raw entry `e` and raw numbers `a` and `b`. -/
private def joinsRaw (e a b : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat a) &&
      decide (decodeNat (firstFrame (afterFrame e)) = decodeNat b) ||
    decide (decodeNat (firstFrame e) = decodeNat b) &&
      decide (decodeNat (firstFrame (afterFrame e)) = decodeNat a)

/-- A parent record `u` of the record `q` with parent entry `e`, read on the context
`c = delimit q ++ e`: a smaller depth, and `e` joins the vertices of `u` and `q`. -/
private def parentRaw (c u : List Bool) : Bool :=
  decide (decodeNat (firstFrame (afterFrame u)) <
      decodeNat (firstFrame (afterFrame (firstFrame c)))) &&
    joinsRaw (afterFrame c) (firstFrame u) (firstFrame (firstFrame c))

/-- `stepOk`, read on the context `c = delimit E ++ R`, a record `p` and the next record `q`, or
the end marker `[]`. -/
private def stepRaw (c p q : List Bool) : Bool :=
  q.isEmpty ||
    decide (decodeNat (firstFrame p) < decodeNat (firstFrame q)) &&
      frameLt (firstFrame (afterFrame (afterFrame q))) (firstFrame c) &&
      decide (decodeNat (afterFrame (afterFrame (afterFrame p))) +
          decodeNat (afterFrame (afterFrame
            (frameAt (firstFrame (afterFrame (afterFrame q))) (firstFrame c)))) ≤
        decodeNat (afterFrame (afterFrame (afterFrame q)))) &&
      anyF parentRaw
        (delimit q ++ frameAt (firstFrame (afterFrame (afterFrame q))) (firstFrame c))
        (afterFrame c)

/-- `recOk`, read on the context `c = delimit N ++ K` and a record `r`. -/
private def recOkRaw (c r : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) < decodeNat (firstFrame c)) &&
    !decide (decodeNat (afterFrame c) < decodeNat (afterFrame (afterFrame (afterFrame r))))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  (!(firstFrame (afterFrame (afterFrame x))).isEmpty &&
      !decide (decodeNat (firstFrame x) < decodeNat (firstFrame (afterFrame (afterFrame x)))) &&
      !(afterFrame (afterFrame (afterFrame x))).isEmpty &&
      allF edgeOkRaw (firstFrame x) (firstFrame (afterFrame x))) &&
    tagsOkRaw (firstFrame (afterFrame x)) (firstFrame w) &&
    (frameLt (firstFrame (afterFrame (afterFrame x))) (delimit [] ++ afterFrame w) &&
      allF recOkRaw (delimit (firstFrame x) ++ afterFrame (afterFrame (afterFrame x)))
        (afterFrame w) &&
      ((afterFrame w).isEmpty ||
        all2 stepRaw (delimit (firstFrame (afterFrame x)) ++ afterFrame w) (afterFrame w)
          (afterFrame (afterFrame w) ++ delimit [])))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BoundedDiameterSpanningTreeInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem not_isEmpty_eq (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
  cases p with
  | nil => rfl
  | cons b p =>
    have h := (decodeNat_eq_zero_iff (b :: p)).not.mpr (List.cons_ne_nil b p)
    simp [Nat.pos_iff_ne_zero, h]

private theorem not_decide_lt (a b : ℕ) : (!decide (a < b)) = decide (b ≤ a) := by
  by_cases h : a < b
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.not_lt.mp h]

-- The fields of a decoded entry.
private theorem edge_fields {e : List Bool} {edge : Edge} (h : bitDecode e = some edge) :
    decodeNat (firstFrame e) = edge.1 ∧ decodeNat (firstFrame (afterFrame e)) = edge.2.1 ∧
      decodeNat (afterFrame (afterFrame e)) = edge.2.2 := by
  obtain ⟨u, v, wt⟩ := edge
  obtain ⟨hu, hvw⟩ := decode_pair_fields h
  obtain ⟨hv, hw⟩ := decode_pair_fields hvw
  exact ⟨decodeNat_eq_of_decode hu, decodeNat_eq_of_decode hv, decodeNat_eq_of_decode hw⟩

-- The fields of a decoded record.
private theorem rec_fields {q : List Bool} {r : Rec} (h : bitDecode q = some r) :
    decodeNat (firstFrame q) = r.1 ∧ decodeNat (firstFrame (afterFrame q)) = r.2.1 ∧
      decodeNat (firstFrame (afterFrame (afterFrame q))) = r.2.2.1 ∧
      decodeNat (afterFrame (afterFrame (afterFrame q))) = r.2.2.2 := by
  obtain ⟨v, dd, j, sq⟩ := r
  obtain ⟨hv, h₁⟩ := decode_pair_fields h
  obtain ⟨hd, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hj, hs⟩ := decode_pair_fields h₂
  exact ⟨decodeNat_eq_of_decode hv, decodeNat_eq_of_decode hd, decodeNat_eq_of_decode hj,
    decodeNat_eq_of_decode hs⟩

-- A decoded record is not empty.
private theorem rec_ne_nil {q : List Bool} {r : Rec} (h : bitDecode q = some r) : q ≠ [] := by
  obtain ⟨v, rest⟩ := r
  obtain ⟨p, t, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  intro he
  have := congrArg List.length he
  simp [length_delimit] at this

private theorem edgeOkRaw_eq (N e : List Bool) {edge : Edge} (h : bitDecode e = some edge) :
    edgeOkRaw N e = edgeOk (decodeNat N) edge := by
  obtain ⟨h₁, h₂, -⟩ := edge_fields h
  simp only [edgeOkRaw, edgeOk, h₁, h₂]

private theorem tagPairRaw_eq {e t e' t' : List Bool} {edge edge' : Edge} {tag tag' : ℕ}
    (he : bitDecode e = some edge) (ht : bitDecode (α := ℕ) t = some tag)
    (he' : bitDecode e' = some edge') (ht' : bitDecode (α := ℕ) t' = some tag') :
    tagPairRaw (delimit e ++ t) e' t' = tagPairOk edge tag edge' tag' := by
  obtain ⟨h₁, h₂, -⟩ := edge_fields he
  obtain ⟨h₁', h₂', -⟩ := edge_fields he'
  simp only [tagPairRaw, tagPairOk, firstFrame_delimit, afterFrame_delimit, h₁, h₂, h₁', h₂',
    decodeNat_eq_of_decode ht, decodeNat_eq_of_decode ht']

private theorem tagRowRaw_eq {E T e t : List Bool} {es : List Edge} {ts : List ℕ} {edge : Edge}
    {tag : ℕ} (hE : bitDecode E = some es) (hT : bitDecode T = some ts)
    (he : bitDecode e = some edge) (ht : bitDecode (α := ℕ) t = some tag) :
    tagRowRaw (delimit E ++ T) e t =
      (decide (es.length = ts.length) && (es.zip ts).all fun q => tagPairOk edge tag q.1 q.2) := by
  simp only [tagRowRaw, firstFrame_delimit, afterFrame_delimit]
  exact all2_decode hE hT fun e' t' edge' tag' he' ht' => tagPairRaw_eq he ht he' ht'

/-- A check of consecutive frames, the last one paired with the end marker `[]`, read on a decoded
list none of whose frames is empty: the chain condition on the list. -/
private theorem chainRaw_eq {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → List Bool → Bool} {Q : α → α → Prop} [DecidableRel Q]
    {c w : List Bool} {as : List α} (hw : bitDecode (α := List α) w = some as)
    (hne : ∀ y b, bitDecode (α := α) y = some b → b ∈ as → y ≠ [])
    (hPQ : ∀ x y a b, bitDecode (α := α) x = some a → bitDecode (α := α) y = some b → y ≠ [] →
      P c x y = decide (Q a b))
    (hend : ∀ x, P c x [] = true) :
    (w.isEmpty || all2 P c w (afterFrame w ++ delimit [])) = decide (as.IsChain Q) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some as at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  cases hf with
  | nil => rfl
  | @cons b a bs' as' hba hrest =>
    have hnil : ((b :: bs').map delimit).flatten.isEmpty = false := by
      cases h : delimit b with
      | nil => have := congrArg List.length h; simp [length_delimit] at this
      | cons _ _ => simp [h]
    have hafter : afterFrame ((b :: bs').map delimit).flatten = (bs'.map delimit).flatten := by
      simp [afterFrame_delimit]
    have hys : (bs'.map delimit).flatten ++ delimit [] =
        ((bs' ++ [[]]).map delimit).flatten := by
      simp
    rw [hnil, Bool.false_or, hafter, hys, all2_frames]
    simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add, decide_true,
      Bool.true_and]
    -- The frames paired with their successors.
    have key : ∀ (b : List Bool) (a : α) (bs' : List (List Bool)) (as' : List α),
        bitDecode b = some a → List.Forall₂ (fun y b => bitDecode (α := α) y = some b) bs' as' →
        (∀ y b, bitDecode (α := α) y = some b → b ∈ a :: as' → y ≠ []) →
        ((b :: bs').zip (bs' ++ [[]])).all (fun p => P c p.1 p.2) =
          decide ((a :: as').IsChain Q) := by
      intro b a bs' as' hba hrest hne'
      induction hrest generalizing b a with
      | nil => simp [hend]
      | @cons b' a' bs'' as'' hba' hrest' ih =>
        have hz : (b :: b' :: bs'').zip ((b' :: bs'') ++ [[]]) =
            (b, b') :: (b' :: bs'').zip (bs'' ++ [[]]) := by simp
        rw [hz, List.all_cons, ih b' a' hba' fun y z hy hz => hne' y z hy
          (List.mem_cons_of_mem a hz)]
        rw [hPQ b b' a a' hba hba' (hne' b' a' hba' (by simp)), Bool.eq_iff_iff]
        simp [List.isChain_cons_cons]
    exact key b a bs' as' hba hrest hne

private theorem tagsOkRaw_eq {E T : List Bool} {es : List Edge} {ts : List ℕ}
    (hE : bitDecode E = some es) (hT : bitDecode T = some ts) :
    tagsOkRaw E T = tagsOk es ts := by
  unfold tagsOkRaw tagsOk
  rw [all2_decode hE hT fun e t edge tag he ht => tagRowRaw_eq hE hT he ht,
    allF_decode hT fun p a hp => by rw [posRaw, not_isEmpty_eq, decodeNat_eq_of_decode hp]]
  congr 1
  cases hpos : ts.all fun t => decide (0 < t)
  · rfl
  · rw [Bool.true_and, Bool.true_and]
    simp only [List.all_eq_true, decide_eq_true_eq] at hpos
    refine chainRaw_eq hT (fun y b hy hb h => ?_) (fun x y a b hx hy hy0 => ?_) (fun x => ?_)
    · subst h
      have := hpos b hb
      rw [← decodeNat_eq_of_decode hy, (decodeNat_eq_zero_iff []).mpr rfl] at this
      exact absurd this (lt_irrefl 0)
    · have hy' : y.isEmpty = false := by cases y <;> simp_all
      simp only [tagLtRaw, hy', Bool.false_or, decodeNat_eq_of_decode hx,
        decodeNat_eq_of_decode hy]
    · rfl

private theorem joinsRaw_eq {e a b : List Bool} {edge : Edge} (he : bitDecode e = some edge) :
    joinsRaw e a b = joins edge (decodeNat a) (decodeNat b) := by
  obtain ⟨h₁, h₂, -⟩ := edge_fields he
  simp only [joinsRaw, joins, h₁, h₂]

private theorem parentRaw_eq {q e u : List Bool} {rq ru : Rec} {edge : Edge}
    (hq : bitDecode q = some rq) (he : bitDecode e = some edge) (hu : bitDecode u = some ru) :
    parentRaw (delimit q ++ e) u = (decide (ru.2.1 < rq.2.1) && joins edge ru.1 rq.1) := by
  obtain ⟨hq₁, hq₂, -, -⟩ := rec_fields hq
  obtain ⟨hu₁, hu₂, -, -⟩ := rec_fields hu
  simp only [parentRaw, firstFrame_delimit, afterFrame_delimit, joinsRaw_eq he, hq₁, hq₂, hu₁,
    hu₂]

private theorem stepRaw_eq {E R p q : List Bool} {es : List Edge} {rs : List Rec} {rp rq : Rec}
    (hE : bitDecode E = some es) (hR : bitDecode R = some rs) (hp : bitDecode p = some rp)
    (hq : bitDecode q = some rq) :
    stepRaw (delimit E ++ R) p q = stepOk es rs rp rq := by
  obtain ⟨hp₁, -, -, hp₄⟩ := rec_fields hp
  obtain ⟨hq₁, -, hq₃, hq₄⟩ := rec_fields hq
  have hq0 : q.isEmpty = false := by
    cases h : q with
    | nil => exact absurd h (rec_ne_nil hq)
    | cons _ _ => rfl
  simp only [stepRaw, stepOk, hq0, Bool.false_or, firstFrame_delimit, afterFrame_delimit,
    frameLt_decode hE, hp₁, hp₄, hq₁, hq₃, hq₄]
  set J := firstFrame (afterFrame (afterFrame q)) with hJ
  by_cases hj : rq.2.2.1 < es.length
  · have hj' : decodeNat J < es.length := by rw [hq₃]; exact hj
    have hej := frameAt_decode hE hj'
    have hget : es[decodeNat J]'hj' = edgeAt es rq.2.2.1 := by
      simp only [edgeAt, List.getD_eq_getElem _ _ hj, hq₃]
    rw [hget] at hej
    obtain ⟨-, -, hw⟩ := edge_fields hej
    rw [hw, anyF_decode hR fun u ru hu => parentRaw_eq hq hej hu]
  · simp [hj]

private theorem recOkRaw_eq (N K r : List Bool) {rr : Rec} (hr : bitDecode r = some rr) :
    recOkRaw (delimit N ++ K) r = recOk (decodeNat N) (decodeNat K) rr := by
  obtain ⟨h₁, -, -, h₄⟩ := rec_fields hr
  simp only [recOkRaw, recOk, firstFrame_delimit, afterFrame_delimit, h₁, h₄, not_decide_lt]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : BoundedDiameterSpanningTreeInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, E, k, K⟩ := i
  obtain ⟨T, R⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hk, hK⟩ := decode_pair_fields hx₂
  obtain ⟨hT, hR⟩ := decode_pair_fields hw
  have hkR : frameLt (firstFrame (afterFrame (afterFrame x))) (delimit [] ++ afterFrame w) =
      decide (k ≤ R.length) := by
    change (undelimitBlocks (afterFrame w)).bind (List.mapM bitDecode) = some R at hR
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hR
    have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
    rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
    have he : delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten := rfl
    rw [he]
    simp only [frameLt, undelimitBlocks_flatten_delimit, List.length_cons,
      decodeNat_eq_of_decode hk, hl, Nat.lt_succ_iff]
  simp only [checkRaw, check]
  rw [not_isEmpty_eq, not_decide_lt, not_isEmpty_eq, allF_decode hE fun e edge he =>
      edgeOkRaw_eq _ e he, tagsOkRaw_eq hE hT, hkR,
    allF_decode hR fun r rr hr => recOkRaw_eq _ _ r hr,
    chainRaw_eq (Q := fun p q => stepOk E R p q = true) hR
      (fun y b hy _ => rec_ne_nil hy)
      (fun p q rp rq hp hq _ => by rw [stepRaw_eq hE hR hp hq, Bool.decide_eq_true])
      (fun p => rfl),
    decodeNat_eq_of_decode hN, decodeNat_eq_of_decode hk, decodeNat_eq_of_decode hK]

private theorem verify_of_decode {x w : List Bool} {i : BoundedDiameterSpanningTreeInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := BoundedDiameterSpanningTreeInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### Comparing a sum of two binary naturals with a binary natural

`polyAddLe` tests `a + b ≤ c` for the values that `Computability.decodeNat` gives three payloads,
as the binary comparison of `Cslib.Complexity.PolynomialEncoding.FrameLoop` compares two: the
payloads are normalized and then read from the low end, one bit of each per step, carrying the sum
and remembering whether the low part of the sum read so far is at most the low part of `c`. -/

-- Membership proofs that compare sums of binary naturals with bounds need this same test; it is
-- kept private here so that it can move to a shared module in one change.

private theorem bitsVal_headD_tail (a : List Bool) :
    bitsVal a = (a.headD false).toNat + 2 * bitsVal a.tail := by
  cases a with
  | nil => rfl
  | cons b l => exact Cslib.Complexity.Karp.EmitSS.bitsVal_cons b l

-- The state `delimit a ++ delimit b ++ delimit c ++ [le, carry]`: the bits of `a`, `b` and `c`
-- still to read, whether the low part of the sum read so far is at most the low part of `c`, and
-- the carry into the next bit.
private def addStep (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let c := firstFrame (afterFrame (afterFrame s))
  let v := afterFrame (afterFrame (afterFrame s))
  let x := a.headD false
  let y := b.headD false
  let z := c.headD false
  let cin := v.tail.headD false
  delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
    [if ((x ^^ y) ^^ cin) == z then v.headD false else z, (x && y) || (cin && (x ^^ y))]))

private theorem add_bit (x y z cin le : Bool) (A B C : ℕ) :
    (x.toNat + 2 * A + (y.toNat + 2 * B) + cin.toNat < z.toNat + 2 * C ∨
        (x.toNat + 2 * A + (y.toNat + 2 * B) + cin.toNat = z.toNat + 2 * C ∧ le = true)) ↔
      (A + B + ((x && y) || (cin && (x ^^ y))).toNat < C ∨
        (A + B + ((x && y) || (cin && (x ^^ y))).toNat = C ∧
          (if ((x ^^ y) ^^ cin) == z then le else z) = true)) := by
  cases x <;> cases y <;> cases z <;> cases cin <;> cases le <;> simp <;> omega

private theorem addStep_iterate : ∀ (k : ℕ) (a b c : List Bool) (le cin : Bool),
    a.length ≤ k → b.length ≤ k → c.length ≤ k →
      addStep^[k + 1] (delimit a ++ (delimit b ++ (delimit c ++ [le, cin]))) =
        delimit [] ++ (delimit [] ++ (delimit [] ++
          [decide (bitsVal a + bitsVal b + cin.toNat < bitsVal c ∨
            (bitsVal a + bitsVal b + cin.toNat = bitsVal c ∧ le = true)), false])) := by
  intro k
  induction k with
  | zero =>
    intro a b c le cin ha hb hc
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : b.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : c.length = 0)]
    cases cin <;> cases le <;> simp [addStep, bitsVal]
  | succ k ih =>
    intro a b c le cin ha hb hc
    rw [Function.iterate_succ_apply]
    have hs : addStep (delimit a ++ (delimit b ++ (delimit c ++ [le, cin]))) =
        delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
          [if ((a.headD false ^^ b.headD false) ^^ cin) == c.headD false then le
            else c.headD false,
            (a.headD false && b.headD false) || (cin && (a.headD false ^^ b.headD false))])) := by
      simp [addStep]
    rw [hs, ih _ _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega),
      bitsVal_headD_tail a, bitsVal_headD_tail b, bitsVal_headD_tail c]
    congr 4
    exact decide_eq_decide.mpr (add_bit _ _ _ _ _ _ _ _).symm

private theorem length_addStep (s : List Bool) : (addStep s).length ≤ s.length + 6 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  simp only [addStep, List.length_append, length_delimit, List.length_tail, List.length_cons,
    List.length_nil]
  omega

private theorem polyBit {g : List Bool → Bool} (hg : IsPolyTime g) :
    IsPolyTime (fun x => [g x]) :=
  hg.comp isPolyTime_singleton

private theorem polyAddStep : IsPolyTime addStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hx := polyHead hF
  have hy := polyHead (hA.comp hF)
  have hz := polyHead ((hA.comp hA).comp hF)
  have hle := polyHead ((hA.comp hA).comp hA)
  have hcin := polyHead (((hA.comp hA).comp hA).comp polyTail)
  have hxy := combine (fun p q => p ^^ q) hx hy
  have heq := combine (fun p q => p == q) (combine (fun p q => p ^^ q) hxy hcin) hz
  have hcout := combine Bool.or (combine Bool.and hx hy) (combine Bool.and hcin hxy)
  have h := polyPack (hF.comp polyTail) (polyPack ((hA.comp hF).comp polyTail)
    (polyPack (((hA.comp hA).comp hF).comp polyTail)
      (polyAppend (polyBit (polyIteB heq hle hz)) (polyBit hcout))))
  convert h using 2 with s
  simp only [addStep, Function.comp_apply, List.singleton_append]

-- The comparison of `normalizeNat a + normalizeNat b` with `normalizeNat c` on
-- `delimit a ++ delimit b ++ c`.
private def addCompare (s : List Bool) : List Bool :=
  let t := delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s)) ++
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame s))) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame s))) ++
        [true, false]))
  afterFrame (afterFrame (afterFrame (addStep^[(bitEncode t).length + 1] t)))

private theorem polyAddCompare : IsPolyTime addCompare := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hinit := polyPack (polyFirstFrame.comp hN)
    (polyPack ((polyAfterFrame.comp polyFirstFrame).comp hN)
      (polyPack ((polyAfterFrame.comp polyAfterFrame).comp hN) (polyConst [true, false])))
  have hiter := IsPolyTime.iterate polyAddStep 18 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_addStep t
    omega)
  exact (hinit.comp hiter).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)

private theorem addCompare_eq (s : List Bool) :
    addCompare s = [decide (decodeNat (firstFrame s) + decodeNat (firstFrame (afterFrame s)) ≤
      decodeNat (afterFrame (afterFrame s))), false] := by
  simp only [addCompare]
  rw [addStep_iterate]
  · simp only [afterFrame_delimit, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      bitsVal_encodeNat, Bool.toNat_false, add_zero, and_true, List.cons.injEq, and_true]
    exact decide_eq_decide.mpr le_iff_lt_or_eq.symm
  all_goals rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; omega

/-- Comparing a sum of two binary naturals with a binary natural is polynomial-time. -/
private theorem polyAddLe {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) ≤ decodeNat (c s)) := by
  have h := (polyPack ha (polyPack hb hc)).comp (polyHead polyAddCompare)
  simpa [Function.comp_def, addCompare_eq] using h

/-! ### The verifier is polynomial-time -/

private theorem polyJoins {e a b : List Bool → List Bool} (he : IsPolyTime e)
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => joinsRaw (e s) (a s) (b s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.or
    (combine Bool.and (polyNatEq (he.comp hF) ha) (polyNatEq (he.comp (hA.comp hF)) hb))
    (combine Bool.and (polyNatEq (he.comp hF) hb) (polyNatEq (he.comp (hA.comp hF)) ha))

private theorem polyTagsOkRaw {E T : List Bool → List Bool} (hE : IsPolyTime E)
    (hT : IsPolyTime T) : IsPolyTime fun s => tagsOkRaw (E s) (T s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- On `delimit c ++ delimit x ++ y`: the context, the middle frame and the rest.
  have hx := hA.comp hF
  have hy := hA.comp hA
  have hPair : IsPolyTime fun s => tagPairRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hu' := hx.comp hF
    have hv' := hx.comp (hA.comp hF)
    have hu := (hF.comp hF).comp hF
    have hv := (hF.comp hF).comp (hA.comp hF)
    exact combine Bool.and
      (combine Bool.or (polyNotB (combine Bool.and (polyNatEq hu' hu) (polyNatEq hv' hv)))
        (polyNatEq hy (hF.comp hA)))
      (polyNotB (combine Bool.and (polyNatEq hu' hv) (polyNatEq hv' hu)))
  have hRow : IsPolyTime fun s => tagRowRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hPair (polyPack hx hy) (hF.comp hF) (hF.comp hA)
  have hPos : IsPolyTime fun s => posRaw (firstFrame s) (afterFrame s) :=
    polyNotB (hA.comp polyIsEmpty)
  have hLt : IsPolyTime fun s => tagLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (hy.comp polyIsEmpty) (polyNatLt hx hy)
  exact combine Bool.and (polyAll2 hRow (polyPack hE hT) hE hT)
    (combine Bool.and (polyAllF hPos (polyConst []) hT)
      (combine Bool.or (hT.comp polyIsEmpty)
        (polyAll2 hLt (polyConst []) hT (polyAppend (hT.comp hA) (polyConst (delimit []))))))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEdge : IsPolyTime fun s => edgeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (hA.comp hF) hF)
      (polyNatLt (hA.comp (hA.comp hF)) hF))
      (polyNotB (polyNatEq (hA.comp hF) (hA.comp (hA.comp hF))))
  have hParent : IsPolyTime fun s => parentRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (hA.comp (hA.comp hF)) (hF.comp (hF.comp (hA.comp hF))))
      (polyJoins (hF.comp hA) (hA.comp hF) (hF.comp (hF.comp hF)))
  -- On `delimit c ++ delimit p ++ q`: the context `c = delimit E ++ R` and the records `p`, `q`.
  have hp := hA.comp hF
  have hq := hA.comp hA
  have hEc := hF.comp hF
  have hRc := hF.comp hA
  have hj := hq.comp (hA.comp (hA.comp hF))
  have hej := polyFrameAt hj hEc
  have hStep : IsPolyTime fun s => stepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (hq.comp polyIsEmpty)
      (combine Bool.and (combine Bool.and (combine Bool.and
        (polyNatLt (hp.comp hF) (hq.comp hF)) (polyFrameLt hj hEc))
        (polyAddLe (hp.comp (hA.comp (hA.comp hA))) (hej.comp (hA.comp hA))
          (hq.comp (hA.comp (hA.comp hA)))))
        (polyAnyF hParent (polyPack hq hej) hRc))
  have hRec : IsPolyTime fun s => recOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (hA.comp hF) (hF.comp hF))
      (polyNotB (polyNatLt (hF.comp hA) (hA.comp (hA.comp (hA.comp hA)))))
  have hN := hX.comp hF
  have hE := hX.comp (hA.comp hF)
  have hk := hX.comp (hA.comp (hA.comp hF))
  have hK := hX.comp (hA.comp (hA.comp hA))
  have hT := hW.comp hF
  have hR := hW.comp hA
  have hinst := combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (hk.comp polyIsEmpty)) (polyNotB (polyNatLt hN hk)))
    (polyNotB (hK.comp polyIsEmpty))) (polyAllF hEdge hN hE)
  have hrecs := combine Bool.and (combine Bool.and
    (polyFrameLt hk (polyPack (polyConst []) hR)) (polyAllF hRec (polyPack hN hK) hR))
    (combine Bool.or (hR.comp polyIsEmpty)
      (polyAll2 hStep (polyPack hE hR) hR (polyAppend (hR.comp hA) (polyConst (delimit [])))))
  exact combine Bool.and (combine Bool.and hinst (polyTagsOkRaw hE hT)) hrecs

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable BoundedDiameterSpanningTreeInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
        polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_rec_le (r : Rec) (B : ℕ) (h₁ : r.1.size ≤ B) (h₂ : r.2.1.size ≤ B)
    (h₃ : r.2.2.1.size ≤ B) (h₄ : r.2.2.2.size ≤ B) : (bitEncode r).length ≤ 7 * B + 3 := by
  obtain ⟨v, dd, j, sq⟩ := r
  change (delimit (bitEncode v) ++ (delimit (bitEncode dd) ++
    (delimit (bitEncode j) ++ bitEncode sq))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  dsimp only at h₁ h₂ h₃ h₄
  omega

private theorem length_encode_recs_le (R : List Rec) (B : ℕ)
    (h : ∀ r ∈ R, (bitEncode r).length ≤ B) : (bitEncode R).length ≤ R.length * (2 * B + 1) := by
  induction R with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons r R ih =>
    have hr := h r (by simp)
    have hR := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode r) ++ bitEncode R).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- **The certificate is short.** On an encoding `x` of an instance, a certificate whose tags are
at most the length `m` of the edge list, with at most `m + 1` records, each with its vertex below
`n`, its depth and index at most `m` and its running weight at most `K`, is at most
`30 (|x| + 1)²` bits long. -/
private theorem length_certificate_le {x : List Bool} {n k K : ℕ} {E : List Edge}
    (hx : bitDecode x = some ((n, E, k, K) : BoundedDiameterSpanningTreeInstance))
    {c : Certificate} (hT : c.1.length = E.length) (hTb : ∀ t ∈ c.1, t ≤ E.length)
    (hR : c.2.length ≤ E.length + 1)
    (hRb : ∀ r ∈ c.2, r.1 < n ∧ r.2.1 ≤ E.length ∧ r.2.2.1 ≤ E.length ∧ r.2.2.2 ≤ K) :
    (bitEncode c).length ≤ 30 * (x.length + 1) ^ 2 := by
  obtain ⟨T, R⟩ := c
  dsimp only at hT hTb hR hRb
  obtain ⟨Np, r₁, rfl, hNp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ep, r₂, rfl, hEp, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨kp, Kp, rfl, -, hKp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  have hm : E.length ≤ Ep.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hEp
  have hsn : n.size ≤ Np.length + 1 := decodeNat_eq_of_decode hNp ▸ size_decodeNat_le Np
  have hsK : K.size ≤ Kp.length + 1 := decodeNat_eq_of_decode hKp ▸ size_decodeNat_le Kp
  have hsm : E.length.size ≤ E.length := Nat.size_le.mpr Nat.lt_two_pow_self
  set X := 2 * Np.length + 1 + (2 * Ep.length + 1 + (2 * kp.length + 1 + Kp.length)) with hX
  have hmX : E.length ≤ X := by omega
  -- The tags.
  have htags : (bitEncode T).length ≤ X * (2 * X + 1) :=
    (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le T E.length
      (fun t ht => (Nat.size_le_size (hTb t ht)).trans hsm)).trans
      (Nat.mul_le_mul (hT ▸ hmX) (by omega))
  -- The records.
  have hrec : ∀ r ∈ R, (bitEncode r).length ≤ 7 * (X + 1) + 3 := by
    intro r hr
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hRb r hr
    refine length_encode_rec_le r (X + 1) ?_ ?_ ?_ ?_
    · exact (Nat.size_le_size h₁.le).trans (by omega)
    · exact (Nat.size_le_size h₂).trans (by omega)
    · exact (Nat.size_le_size h₃).trans (by omega)
    · exact (Nat.size_le_size h₄).trans (by omega)
  have hrecs := length_encode_recs_le R _ hrec
  have hrecs' : (bitEncode R).length ≤ (X + 1) * (2 * (7 * (X + 1) + 3) + 1) :=
    hrecs.trans (Nat.mul_le_mul (by omega) le_rfl)
  change (delimit (bitEncode T) ++ bitEncode R).length ≤ 30 * (_ + 1) ^ 2
  simp only [List.length_append, length_delimit]
  rw [← hX]
  nlinarith

/-- **K-SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem kSpanningTree_mem_NP :
    kSpanningTreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 30 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BoundedDiameterSpanningTreeInstance) x with
  | none =>
    simp [kSpanningTreeDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [kSpanningTreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨n, E, k, K⟩ := i
      obtain ⟨c, hc, hT, hTb, hR, hRb⟩ := check_complete hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using length_certificate_le hx hT hTb hR hRb
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.KSpanningTree
