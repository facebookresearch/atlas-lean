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
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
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

Weights are only added and compared, never enumerated, so the certificate stays short when `K` is
large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance and a subtree
  (the listed vertices with their parent edges: every vertex reaches the root along parent edges,
  and there is one edge fewer than vertices) with at least `k` vertices and weight at most `K`. A
  well-formed instance with such a subtree passes the certificate that tags the entries
  `1, 2, …`, roots the tree at its least vertex, and takes distances to the root as depths; on an
  encoding `x` it has at most `40 (|x| + 1)³` bits (`length_certificateOf_le`).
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
    (decide (i.2.2.1 < c.2.length + 1) && c.2.all (recOk i.1 i.2.2.2) &&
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
    simp only [List.length_nil, zero_add, Nat.lt_one_iff] at hkR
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

end MetaMathlibExt.Complexity.NPComplete.KSpanningTree
