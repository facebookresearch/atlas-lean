/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# MAXIMUM LEAF SPANNING TREE belongs to NP

A certificate for an instance `(n, E, K)` is a tuple `(c₁, c₂, T, R, L)`: an edge list `T`, a
record `(v, d, a, b)` for each vertex `v` (a depth `d` and an edge `(a, b)`), a list `L` of leaves,
and two GRAPH COLORING certificates `c₁` and `c₂`. The check `check i c` asks that

* the GRAPH COLORING check `GraphColoring.Verification.ok` accepts the instance `(n, E, n)` with
  `c₁` and the instance `(n, T, n)` with `c₂`. Every graph on `n` vertices is `n`-colorable, so the
  first makes `(n, E, K)` well formed apart from `0 < n`, and the second makes `T`
  duplicate-free;
* every edge of `T` is in `E`, and `T` has `n - 1` edges (so `0 < n`);
* there are `n` records, with strictly increasing vertices below `n`, so each vertex has a record;
  the record of each vertex `v ≠ 0` has its edge in `T`, and that edge joins `v` to the vertex of
  some record of smaller depth. Following these edges, every vertex reaches `0` in the graph of `T`;
* the leaves are strictly increasing and below `n`, there are at least `K` of them, and each is an
  endpoint of an edge of `T` and of no two different edges of `T`.

The edges `T'` of `E` that lie in `T` then form a spanning tree of the graph of `(n, E, K)` with at
least `K` leaves. Vertices, depths and the bound are only compared, never enumerated.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance, and
  a well-formed feasible instance has a passing certificate (depths are distances to `0` in the
  tree) of at most `200 (|x| + 1)²` bits on an encoding `x`.
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and the polynomial-time GRAPH COLORING
  check `GraphColoring.Verification.gcCheck`; `checkRaw_eq` relates it to `check`.
* `maximumLeafSpanningTree_mem_NP`: MAXIMUM LEAF SPANNING TREE belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- A vertex record `(v, d, a, b)`: the vertex `v`, its depth `d` and its edge `(a, b)`. -/
private abbrev VRec := ℕ × ℕ × ℕ × ℕ

/-- The certificate `(c₁, c₂, T, R, L)`: GRAPH COLORING certificates `c₁` and `c₂`, the edges `T`,
the vertex records `R` and the leaves `L`. -/
private abbrev Certificate := List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List VRec × List ℕ

/-- Equality of pairs, component by component. -/
private def pairEq (e f : ℕ × ℕ) : Bool := decide (e.1 = f.1) && decide (e.2 = f.2)

/-- The vertex `v` is an endpoint of the edge `e`. -/
private def touches (v : ℕ) (e : ℕ × ℕ) : Bool := decide (e.1 = v) || decide (e.2 = v)

/-- The record `σ` lies below the record `ρ`: it has smaller depth, and the edge of `ρ` joins the
vertices of `ρ` and `σ`. -/
private def below (ρ σ : VRec) : Bool :=
  decide (σ.2.1 < ρ.2.1) &&
    (decide (ρ.2.2.1 = ρ.1) && decide (ρ.2.2.2 = σ.1) ||
      decide (ρ.2.2.1 = σ.1) && decide (ρ.2.2.2 = ρ.1))

/-- The record `ρ` is that of the vertex `0`, or its edge lies in `T` and some record of `R` lies
below it. -/
private def recOk (T : List (ℕ × ℕ)) (R : List VRec) (ρ : VRec) : Bool :=
  decide (ρ.1 = 0) || (T.any (pairEq ρ.2.2) && R.any (below ρ))

/-- The vertex `v` is an endpoint of some edge of `T`, and any two edges of `T` with endpoint `v`
are equal. -/
private def leafOk (T : List (ℕ × ℕ)) (v : ℕ) : Bool :=
  T.any (touches v) && T.all fun e => T.all fun f => !touches v e || !touches v f || pairEq e f

/-- The list `l` is nonempty, and its keys followed by the key of `s` increase strictly. -/
private def ascending {α : Type} (key : α → ℕ) (l : List α) (s : α) : Bool :=
  decide (l.length = (l.tail ++ [s]).length) &&
    (l.zip (l.tail ++ [s])).all fun p => decide (key p.1 < key p.2)

/-- The check of a certificate `(c₁, c₂, T, R, L)` against an instance `(n, E, K)`. -/
private def check (i : MaximumLeafSpanningTreeInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 &&
    GraphColoring.Verification.ok i.1 i.1 c.2.2.1 c.2.1 &&
    c.2.2.1.all (fun e => i.2.1.any (pairEq e)) &&
    decide (c.2.2.1.length + 1 = i.1) && decide (c.2.2.2.1.length = i.1) &&
    ascending (·.1) c.2.2.2.1 (i.1, 0, 0, 0) && c.2.2.2.1.all (recOk c.2.2.1 c.2.2.2.1) &&
    (c.2.2.2.2.isEmpty || ascending id c.2.2.2.2 i.1) &&
    decide (i.2.2 < c.2.2.2.2.length + 1) && c.2.2.2.2.all (leafOk c.2.2.1)

private theorem pairEq_iff {e f : ℕ × ℕ} : pairEq e f = true ↔ e = f := by
  simp [pairEq, Prod.ext_iff]

private theorem ascending_zip {α : Type} {key : α → ℕ} {s : α} :
    ∀ {l : List α}, (l.zip (l.tail ++ [s])).all (fun p => decide (key p.1 < key p.2)) = true →
      (l.map key).Pairwise (· < ·) ∧ ∀ a ∈ l, key a < key s
  | [], _ => by simp
  | [a], h => by simpa using h
  | a :: b :: t, h => by
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, h'⟩ := h
    obtain ⟨hp, hs⟩ := ascending_zip (l := b :: t) (by simpa using h')
    refine ⟨List.pairwise_cons.2 ⟨fun y hy => ?_, hp⟩, fun c hc => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hab
      · exact hab.trans ((List.pairwise_cons.1 hp).1 _ (List.mem_map_of_mem hc))
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact hab.trans (hs _ (by simp))
      · exact hs _ hc

/-- If `l` followed by `s` ascends, the keys of `l` increase strictly and stay below that of `s`. -/
private theorem ascending_spec {α : Type} {key : α → ℕ} {l : List α} {s : α}
    (h : ascending key l s = true) : (l.map key).Pairwise (· < ·) ∧ ∀ a ∈ l, key a < key s := by
  simp only [ascending, Bool.and_eq_true] at h
  exact ascending_zip h.2

private theorem zip_ascending {α : Type} {key : α → ℕ} {s : α} :
    ∀ {l : List α}, (l.map key).Pairwise (· < ·) → (∀ a ∈ l, key a < key s) →
      (l.zip (l.tail ++ [s])).all (fun p => decide (key p.1 < key p.2)) = true
  | [], _, _ => rfl
  | [a], _, hs => by simpa using hs a (by simp)
  | a :: b :: t, hp, hs => by
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons, List.mem_map] at hp
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hp.1 _ (Or.inl rfl), ?_⟩
    have := zip_ascending (l := b :: t) (by simpa using hp.2) fun c hc => hs c (by simp_all)
    simpa using this

/-- Conversely, a nonempty list whose keys increase strictly and stay below that of `s` ascends. -/
private theorem ascending_of {α : Type} {key : α → ℕ} {l : List α} {s : α} (hne : l ≠ [])
    (hp : (l.map key).Pairwise (· < ·)) (hs : ∀ a ∈ l, key a < key s) :
    ascending key l s = true := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [ascending, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by simp, zip_ascending hp hs⟩

/-- `n` strictly increasing numbers below `n` include every number below `n`. -/
private theorem mem_of_pairwise {l : List ℕ} {n : ℕ} (hp : l.Pairwise (· < ·))
    (hb : ∀ a ∈ l, a < n) (hl : l.length = n) {v : ℕ} (hv : v < n) : v ∈ l := by
  have hnd : l.Nodup := hp.imp ne_of_lt
  have hsub : l.toFinset ⊆ Finset.range n := fun a ha =>
    Finset.mem_range.2 (hb a (List.mem_toFinset.1 ha))
  have hcard : (Finset.range n).card ≤ l.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, hl, Finset.card_range]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  exact List.mem_toFinset.1 (heq ▸ Finset.mem_range.2 hv)

/-- **Soundness.** A passing certificate gives a well-formed instance whose graph has a spanning
tree with at least `K` leaves. -/
private theorem check_sound {i : MaximumLeafSpanningTreeInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MaximumLeafSpanningTreeFeasible i := by
  classical
  obtain ⟨n, es, K⟩ := i
  obtain ⟨c₁, c₂, T, R, L⟩ := c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
    at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc₁, hc₂⟩, hsub⟩, hT⟩, hR⟩, hasc⟩, hrec⟩, hL⟩, hK⟩, hleaf⟩ := h
  have hwf := (GraphColoring.Verification.sound hc₁).1
  have hTnd := (GraphColoring.Verification.sound hc₂).1.1
  have hn : 0 < n := by omega
  have hTes : ∀ e ∈ T, e ∈ es := by
    intro e he
    obtain ⟨f, hf, hef⟩ := List.any_eq_true.1 (hsub e he)
    rwa [pairEq_iff.1 hef]
  -- The edges of `es` that lie in `T`, in the order of `es`.
  set T' := es.filter fun e => decide (e ∈ T) with hT'
  have hmem : ∀ e, e ∈ T' ↔ e ∈ T := by
    intro e
    simp only [T', List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hTes e h, h⟩⟩
  have hperm : T'.Perm T := (List.perm_ext_iff_of_nodup (hwf.1.filter _) hTnd).2 hmem
  refine ⟨⟨hn, hwf⟩, T', List.filter_sublist, hwf.1.filter _, ?_, ?_, ?_⟩
  · change T'.length = n - 1
    rw [hperm.length_eq]
    omega
  · change (Cslib.Complexity.Karp.edgeGraph n T').Connected
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    -- Every vertex with a record reaches `0`, by induction on the depth of its record.
    have hreach : ∀ d, ∀ ρ ∈ R, ρ.2.1 = d → ∀ h : ρ.1 < n,
        (Cslib.Complexity.Karp.edgeGraph n T').Reachable ⟨0, hn⟩ ⟨ρ.1, h⟩ := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        rintro ⟨v, dv, a, b⟩ hρ hd hv
        dsimp only at hd hv ⊢
        have hok := hrec _ hρ
        simp only [recOk, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
          List.any_eq_true] at hok
        rcases hok with h0 | ⟨⟨f, hf, hef⟩, ⟨w, dw, a', b'⟩, hσ, hb⟩
        · have : (⟨v, hv⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext h0
          rw [this]
        · have he : (a, b) ∈ T := (pairEq_iff.1 hef) ▸ hf
          obtain ⟨ha, hb', hab, -⟩ := hwf.2 _ (hTes _ he)
          simp only [below, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb ha hb' hab
          obtain ⟨hlt, hj⟩ := hb
          have hwn : w < n := by rcases hj with ⟨-, rfl⟩ | ⟨rfl, -⟩ <;> assumption
          have hadj : (Cslib.Complexity.Karp.edgeGraph n T').Adj ⟨w, hwn⟩ ⟨v, hv⟩ := by
            simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
              Fin.mk.injEq, hmem]
            rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨fun h => hab h.symm, Or.inr he⟩
            · exact ⟨hab, Or.inl he⟩
          exact (ih dw (hd ▸ hlt) _ hσ rfl hwn).trans hadj.reachable
    have hkey := ascending_spec hasc
    have hcov : ∀ v : Fin n,
        (Cslib.Complexity.Karp.edgeGraph n T').Reachable ⟨0, hn⟩ v := by
      intro v
      have hvR := mem_of_pairwise hkey.1 (fun a ha => by
          obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 ha
          exact hkey.2 ρ hρ) (by simp [hR]) v.2
      obtain ⟨ρ, hρ, hρv⟩ := List.mem_map.1 hvR
      have := hreach _ ρ hρ rfl (hρv ▸ v.2)
      rwa [show (⟨ρ.1, hρv ▸ v.2⟩ : Fin n) = v from Fin.ext hρv] at this
    exact ⟨fun u v => (hcov u).symm.trans (hcov v)⟩
  · have hLs : L.Pairwise (· < ·) ∧ ∀ a ∈ L, a < n := by
      rcases hL with h0 | ha
      · rw [List.isEmpty_iff] at h0
        simp [h0]
      · simpa using ascending_spec ha
    let leaves : Finset (Fin n) := Finset.univ.filter fun v => (v : ℕ) ∈ L
    have hcard : leaves.card = L.length := by
      have hmap : leaves.map Fin.valEmbedding = L.toFinset := by
        ext a
        simp only [leaves, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, List.mem_toFinset]
        constructor
        · rintro ⟨b, hb, rfl⟩
          exact hb
        · intro ha
          exact ⟨⟨a, hLs.2 a ha⟩, ha, rfl⟩
      rw [← Finset.card_map Fin.valEmbedding, hmap,
        List.toFinset_card_of_nodup (hLs.1.imp ne_of_lt)]
    refine ⟨leaves, by change K ≤ leaves.card; omega, fun v hv => ?_⟩
    have hvL : (v : ℕ) ∈ L := (Finset.mem_filter.1 hv).2
    have hok := hleaf _ hvL
    simp only [leafOk, touches, pairEq, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_true_eq,
      decide_eq_false_iff_not] at hok
    obtain ⟨⟨e, he, het⟩, huniq⟩ := hok
    refine ⟨e, ⟨(hmem e).2 he, het⟩, fun f hf => ?_⟩
    rcases huniq f ((hmem f).1 hf.1) e he with (h | h) | h
    · exact absurd hf.2 (not_or.2 h)
    · exact absurd het (not_or.2 h)
    · exact Prod.ext h.1 h.2

/-- In a connected graph, every vertex other than `r` has a neighbour closer to `r`. -/
private theorem exists_adj_dist_lt {V : Type} {G : SimpleGraph V} (hG : G.Connected) {r v : V}
    (hv : v ≠ r) : ∃ u, G.Adj v u ∧ G.dist u r < G.dist v r := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v r
  cases p with
  | nil => exact absurd rfl hv
  | cons h q =>
    refine ⟨_, h, ?_⟩
    have := SimpleGraph.dist_le q
    rw [SimpleGraph.Walk.length_cons] at hp
    omega

/-- In a connected graph on `n` vertices, distances are below `n`. -/
private theorem dist_lt_of_connected {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (u v : Fin n) : G.dist u v < n := by
  obtain ⟨p, hp, hlen⟩ := hG.exists_path_of_dist u v
  have := hp.length_lt
  rw [hlen, Fintype.card_fin] at this
  exact this

/-- A bound on the encoding of a list from a bound on the encodings of its entries. -/
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) {B : ℕ}
    (h : ∀ a ∈ l, (bitEncode a).length ≤ B) : (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons]
    nlinarith

/-- A bound on the encoding of a vertex record with entries below `M`. -/
private theorem length_encode_vrec_le (ρ : VRec) {M : ℕ} (h₁ : ρ.1 < M) (h₂ : ρ.2.1 < M)
    (h₃ : ρ.2.2.1 < M) (h₄ : ρ.2.2.2 < M) : (bitEncode ρ).length ≤ 7 * M + 3 := by
  have hs : ∀ a : ℕ, a < M → a.size ≤ M := fun a ha =>
    Nat.size_le.2 (ha.trans Nat.lt_two_pow_self)
  change (delimit (bitEncode ρ.1) ++ (delimit (bitEncode ρ.2.1) ++
    (delimit (bitEncode ρ.2.2.1) ++ bitEncode ρ.2.2.2))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := hs _ h₁
  have := hs _ h₂
  have := hs _ h₃
  have := hs _ h₄
  omega

/-- **Completeness.** A well-formed instance whose graph has a spanning tree with at least `K`
leaves passes a certificate of at most `200 (|x| + 1)²` bits on an encoding `x`. -/
private theorem check_complete {x : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((n, es, K) : MaximumLeafSpanningTreeInstance))
    (hw : WellFormed (n, es, K)) (hf : MaximumLeafSpanningTreeFeasible (n, es, K)) :
    ∃ c : Certificate, check (n, es, K) c = true ∧
      (bitEncode c).length ≤ 200 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨hn, hgc⟩ := hw
  obtain ⟨T, hTsub, hTnd, hTlen, hconn, leaves, hK, hleaves⟩ := hf
  dsimp only at hn hTlen hconn hK hleaves
  have hTes : ∀ e ∈ T, e ∈ es := fun e he => hTsub.subset he
  -- The GRAPH COLORING certificates: every graph on `n` vertices is `n`-colorable.
  have hcol : ∀ E : List (ℕ × ℕ), GraphColoring.GraphColoringFeasible (n, E, n) := fun E => by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n E).colorable_of_fintype
  obtain ⟨c₁, hc₁, hc₁len, hc₁b⟩ := GraphColoring.Verification.complete (K := n) hgc (hcol es)
  have hgcT : GraphColoring.WellFormed (n, T, n) := by
    refine ⟨hTnd, fun e he => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hgc.2 e (hTes e he)
    exact ⟨h₁, h₂, h₃, fun h => h₄ (hTes _ h)⟩
  obtain ⟨c₂, hc₂, hc₂len, hc₂b⟩ := GraphColoring.Verification.complete hgcT (hcol T)
  -- The records: depths are distances to `0`, and edges lead to a neighbour closer to `0`.
  set G := Cslib.Complexity.Karp.edgeGraph n T with hG
  let r : Fin n := ⟨0, hn⟩
  let par : Fin n → Fin n := fun v =>
    if hv : v = r then r else Classical.choose (exists_adj_dist_lt hconn hv)
  have hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ G.dist (par v) r < G.dist v r := by
    intro v hv
    simp only [par, hv, ↓reduceDIte]
    exact Classical.choose_spec (exists_adj_dist_lt hconn hv)
  let edge : Fin n → ℕ × ℕ := fun v =>
    if ((v : ℕ), (par v : ℕ)) ∈ T then ((v : ℕ), (par v : ℕ)) else ((par v : ℕ), (v : ℕ))
  let recOf : ℕ → VRec := fun v =>
    if hv : v < n then (v, G.dist ⟨v, hv⟩ r, (edge ⟨v, hv⟩).1, (edge ⟨v, hv⟩).2) else (v, 0, 0, 0)
  have hrecOf : ∀ v : Fin n,
      recOf v = ((v : ℕ), G.dist v r, (edge v).1, (edge v).2) := by
    intro v
    simp only [recOf, v.2, ↓reduceDIte]
  let R := (List.range n).map recOf
  have hRkeys : R.map (·.1) = List.range n := by
    simp only [R, List.map_map]
    conv_rhs => rw [← List.map_id (List.range n)]
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp_apply, id_eq, recOf]
    split <;> rfl
  -- The leaves, in increasing order.
  let L := (List.range n).filter fun v => decide (∃ h : v < n, (⟨v, h⟩ : Fin n) ∈ leaves)
  have hLnd : L.Nodup := List.nodup_range.filter _
  have hLlt : ∀ v ∈ L, v < n := fun v hv => List.mem_range.1 (List.mem_filter.1 hv).1
  have hLcard : L.length = leaves.card := by
    have hmap : leaves.map Fin.valEmbedding = L.toFinset := by
      ext a
      simp only [L, Finset.mem_map, Fin.valEmbedding_apply, List.mem_toFinset, List.mem_filter,
        List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨b.2, b.2, hb⟩
      · rintro ⟨ha, h, hb⟩
        exact ⟨⟨a, ha⟩, hb, rfl⟩
    rw [← List.toFinset_card_of_nodup hLnd, ← hmap, Finset.card_map]
  refine ⟨(c₁, c₂, T, R, L), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc₁, hc₂⟩, ?_⟩, by omega⟩, by simp [R]⟩, ?_⟩, ?_⟩, ?_⟩, by omega⟩, ?_⟩
    · intro e he
      exact List.any_eq_true.2 ⟨e, hTes e he, pairEq_iff.2 rfl⟩
    · refine ascending_of (by simp [R]; omega) ?_ ?_
      · rw [hRkeys]
        exact List.pairwise_lt_range
      · intro ρ hρ
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hρ
        simp only [recOf]
        split <;> simp_all
    · intro ρ hρ
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hρ
      have hvn := List.mem_range.1 hv
      rw [show recOf v = recOf (⟨v, hvn⟩ : Fin n) from rfl, hrecOf]
      simp only [recOk, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.any_eq_true]
      by_cases h0 : v = 0
      · exact Or.inl h0
      right
      have hne : (⟨v, hvn⟩ : Fin n) ≠ r := fun h => h0 (congrArg Fin.val h)
      obtain ⟨hadj, hlt⟩ := hpar _ hne
      simp only [G, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
      have hedge : edge ⟨v, hvn⟩ ∈ T := by
        simp only [edge]
        split
        · assumption
        · rcases hadj.2 with h | h
          · contradiction
          · exact h
      refine ⟨⟨_, hedge, pairEq_iff.2 rfl⟩, recOf (par ⟨v, hvn⟩), ?_, ?_⟩
      · exact List.mem_map.2 ⟨_, List.mem_range.2 (par ⟨v, hvn⟩).2, rfl⟩
      · rw [hrecOf]
        simp only [below, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨hlt, ?_⟩
        simp only [edge]
        split
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    · by_cases hL0 : L = []
      · exact Or.inl (by simp [hL0])
      · exact Or.inr (ascending_of hL0 (by simpa using (List.pairwise_lt_range).filter _) hLlt)
    · intro v hv
      obtain ⟨hvn, -, hvl⟩ : ∃ h : v < n, v < n ∧ (⟨v, h⟩ : Fin n) ∈ leaves := by
        simpa [L] using hv
      obtain ⟨e, ⟨he, het⟩, huniq⟩ := hleaves _ hvl
      simp only [leafOk, touches, pairEq, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_true_eq,
        decide_eq_false_iff_not]
      refine ⟨⟨e, he, het⟩, fun f hf g hg => ?_⟩
      by_cases hft : f.1 = v ∨ f.2 = v
      · by_cases hgt : g.1 = v ∨ g.2 = v
        · have h₁ := huniq f ⟨hf, hft⟩
          have h₂ := huniq g ⟨hg, hgt⟩
          exact Or.inr ⟨by rw [h₁, h₂], by rw [h₁, h₂]⟩
        · exact Or.inl (Or.inr (not_or.1 hgt))
      · exact Or.inl (Or.inl (not_or.1 hft))
  · -- The certificate is short.
    have hes : es.length ≤ x.length :=
      Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    have hTl : T.length ≤ es.length := hTsub.length_le
    have hLl : L.length ≤ n := by
      rw [hLcard]
      simpa using leaves.card_le_univ
    have e₁ := GraphColoring.Verification.witness_length_le c₁ (2 * es.length) hc₁b
    have e₂ := GraphColoring.Verification.witness_length_le c₂ (2 * T.length) hc₂b
    have e₃ := GraphColoring.Verification.witness_length_le T n fun e he =>
      ⟨(hgc.2 e (hTes e he)).1, (hgc.2 e (hTes e he)).2.1⟩
    have e₄ : (bitEncode R).length ≤ R.length * (2 * (7 * n + 3) + 1) := by
      refine length_encode_list_le R fun ρ hρ => ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hρ
      have hvn := List.mem_range.1 hv
      rw [show recOf v = recOf (⟨v, hvn⟩ : Fin n) from rfl, hrecOf]
      refine length_encode_vrec_le _ hvn (dist_lt_of_connected hconn _ _) ?_ ?_ <;>
      · simp only [edge]
        split <;> simp [hvn]
    have e₅ := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le L n hLl hLlt
    have hRl : R.length = n := by simp [R]
    rw [hc₁len] at e₁
    rw [hc₂len] at e₂
    rw [hRl] at e₄
    change (delimit (bitEncode c₁) ++ (delimit (bitEncode c₂) ++ (delimit (bitEncode T) ++
      (delimit (bitEncode R) ++ bitEncode L)))).length ≤ _
    simp only [List.length_append, length_delimit]
    have hX : n ≤ x.length + 1 := by omega
    have b₁ : es.length * (6 * (2 * es.length) + 3) ≤ 15 * (x.length + 1) ^ 2 := by nlinarith
    have b₂ : T.length * (6 * (2 * T.length) + 3) ≤ 15 * (x.length + 1) ^ 2 := by nlinarith
    have b₃ : T.length * (6 * n + 3) ≤ 9 * (x.length + 1) ^ 2 := by nlinarith
    have b₄ : n * (2 * (7 * n + 3) + 1) ≤ 21 * (x.length + 1) ^ 2 := by nlinarith
    have b₅ : n * (2 * n + 1) ≤ 3 * (x.length + 1) ^ 2 := by nlinarith
    have hY : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    linarith

/-! ### The check on raw bit strings -/

/-- The GRAPH COLORING instance `(n, E, n)` read off raw `n` and `E`. Sibling membership proofs
carry the same glue. -/
private def gcInst (N E : List Bool) : List Bool := delimit N ++ delimit E ++ N

/-- Equal pairs, read on `delimit e ++ f`. -/
private def pairEqRaw (e f : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame f)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame f))

/-- The edge `e` lies in the list `es`, read on `delimit es ++ e`. -/
private def inListRaw (es e : List Bool) : Bool := anyF pairEqRaw e es

/-- The vertex `v` is an endpoint of the edge `e`, read on `delimit v ++ e`. -/
private def touchesRaw (v e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat v) || decide (decodeNat (afterFrame e) = decodeNat v)

/-- The record `σ` lies below the record `ρ`, read on `delimit ρ ++ σ`. -/
private def belowRaw (ρ σ : List Bool) : Bool :=
  decide (decodeNat (firstFrame (afterFrame σ)) < decodeNat (firstFrame (afterFrame ρ))) &&
    (decide (decodeNat (firstFrame (afterFrame (afterFrame ρ))) = decodeNat (firstFrame ρ)) &&
        decide (decodeNat (afterFrame (afterFrame (afterFrame ρ))) = decodeNat (firstFrame σ)) ||
      decide (decodeNat (firstFrame (afterFrame (afterFrame ρ))) = decodeNat (firstFrame σ)) &&
        decide (decodeNat (afterFrame (afterFrame (afterFrame ρ))) = decodeNat (firstFrame ρ)))

/-- A record `ρ`, read on `delimit (delimit T ++ R) ++ ρ`. -/
private def recOkRaw (c ρ : List Bool) : Bool :=
  (firstFrame ρ).isEmpty ||
    (anyF pairEqRaw (afterFrame (afterFrame ρ)) (firstFrame c) && anyF belowRaw ρ (afterFrame c))

/-- Two edges `e` and `f` with endpoint `v` are equal, read on `delimit (delimit v ++ e) ++ f`. -/
private def leafPairRaw (c f : List Bool) : Bool :=
  !touchesRaw (firstFrame c) (afterFrame c) || !touchesRaw (firstFrame c) f ||
    pairEqRaw (afterFrame c) f

/-- The pairs of edges of `T` with endpoint `v` whose first edge is `e`, read on
`delimit (delimit v ++ T) ++ e`. -/
private def leafRowRaw (c e : List Bool) : Bool :=
  allF leafPairRaw (delimit (firstFrame c) ++ e) (afterFrame c)

/-- A leaf `v`, read on `delimit T ++ v`. -/
private def leafOkRaw (T v : List Bool) : Bool :=
  anyF touchesRaw v T && allF leafRowRaw (delimit v ++ T) T

/-- The vertices of two records increase, read on `delimit c ++ delimit ρ ++ σ`. -/
private def keyLtRaw (_c ρ σ : List Bool) : Bool :=
  decide (decodeNat (firstFrame ρ) < decodeNat (firstFrame σ))

/-- Two numbers increase, read on `delimit c ++ delimit a ++ b`. -/
private def natLtRaw (_c a b : List Bool) : Bool := decide (decodeNat a < decodeNat b)

/-- The raw record `(n, 0, 0, 0)` of a raw `n`, placed after the last record. -/
private def sentinel (N : List Bool) : List Bool := delimit N ++ [false, false]

/-- The check on the raw fields `N`, `E`, `K` of an instance and `C₁`, `C₂`, `T`, `R`, `L` of a
certificate. -/
private def checkFields (N E K C₁ C₂ T R L : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst N E) C₁ &&
    GraphColoring.Verification.gcCheck (gcInst N T) C₂ && allF inListRaw E T &&
    frameCountEq N (delimit [] ++ T) && frameCountEq N R &&
    all2 keyLtRaw [] R (afterFrame R ++ delimit (sentinel N)) && allF recOkRaw (delimit T ++ R) R &&
    (L.isEmpty || all2 natLtRaw [] L (afterFrame L ++ delimit N)) &&
    frameLt K (delimit [] ++ L) && allF leafOkRaw T L

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  checkFields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
    (firstFrame (afterFrame (afterFrame (afterFrame w))))
    (afterFrame (afterFrame (afterFrame (afterFrame w))))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaximumLeafSpanningTreeInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem bitDecode_pair_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (x : List Bool) :
    bitDecode (α := α × β) x = (match undelimit x with
      | none => none
      | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
        | some a, some b => some (a, b)
        | _, _ => none) := rfl

private theorem decode_gcInst (N E : List Bool) {es : List (ℕ × ℕ)}
    (hE : bitDecode (α := List (ℕ × ℕ)) E = some es) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (gcInst N E) =
      some (decodeNat N, es, decodeNat N) := by
  rw [gcInst, bitDecode_pair_eq, List.append_assoc, undelimit_delimit]
  dsimp only
  rw [bitDecode_pair_eq, undelimit_delimit]
  dsimp only
  have hN : bitDecode (α := ℕ) N = some (decodeNat N) := rfl
  rw [hN, hE]

private theorem gcCheck_eq {N E C : List Bool} {n : ℕ} {es cs : List (ℕ × ℕ)}
    (hN : bitDecode (α := ℕ) N = some n) (hE : bitDecode E = some es)
    (hC : bitDecode C = some cs) :
    GraphColoring.Verification.gcCheck (gcInst N E) C =
      GraphColoring.Verification.ok n n es cs := by
  rw [GraphColoring.Verification.gcCheck, decode_gcInst N E hE, hC, decodeNat_of_decode hN]

private theorem blocks_of_decode' {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧ bs.mapM bitDecode = some as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, hm⟩

/-- After its first frame, a list decodes to its tail; with a decoding frame appended, to the tail
followed by the frame's value. -/
private theorem decode_shift {α : Type} [BitstringEncoding α] {x s : List Bool} {as : List α}
    {b : α} (hx : bitDecode (α := List α) x = some as) (hs : bitDecode (α := α) s = some b) :
    bitDecode (α := List α) (afterFrame x ++ delimit s) = some (as.tail ++ [b]) := by
  obtain ⟨bs, hb, hm⟩ := blocks_of_decode' hx
  have hxe : x = (bs.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have he : afterFrame x ++ delimit s = ((bs.tail ++ [s]).map delimit).flatten := by
    subst hxe
    cases bs with
    | nil => simp
    | cons b₀ bs => simp [afterFrame_delimit]
  change (undelimitBlocks (afterFrame x ++ delimit s)).bind (List.mapM bitDecode) = _
  rw [he, undelimitBlocks_flatten_delimit, Option.bind_some]
  apply List.mapM_eq_some_iff_forall₂.mpr
  cases List.mapM_eq_some_iff_forall₂.mp hm with
  | nil => exact List.Forall₂.cons hs List.Forall₂.nil
  | cons _ hrest => exact List.rel_append hrest (List.Forall₂.cons hs List.Forall₂.nil)

private theorem decode_sentinel (N : List Bool) :
    bitDecode (α := VRec) (sentinel N) = some (decodeNat N, 0, 0, 0) := by
  rw [sentinel, bitDecode_pair_eq, undelimit_delimit]
  dsimp only
  have hN : bitDecode (α := ℕ) N = some (decodeNat N) := rfl
  have h0 : bitDecode (α := ℕ × ℕ × ℕ) [false, false] = some (0, 0, 0) := rfl
  rw [hN, h0]

private theorem frameCountEq_cons_nil {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) (d : List Bool) :
    frameCountEq d (delimit [] ++ x) = decide (as.length + 1 = decodeNat d) := by
  obtain ⟨bs, hb, hm⟩ := blocks_of_decode' h
  have hl := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
  simp [frameCountEq, Cslib.Complexity.PolynomialEncoding.blocks_delimit, hb, hl]

private theorem frameLt_cons_nil {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) (j : List Bool) :
    frameLt j (delimit [] ++ x) = decide (decodeNat j < as.length + 1) := by
  obtain ⟨bs, hb, hm⟩ := blocks_of_decode' h
  have hl := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
  simp [frameLt, Cslib.Complexity.PolynomialEncoding.blocks_delimit, hb, hl]

private theorem pairEqRaw_eq {e f : List Bool} {p q : ℕ × ℕ} (he : bitDecode e = some p)
    (hf : bitDecode f = some q) : pairEqRaw e f = pairEq p q := by
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  obtain ⟨hf₁, hf₂⟩ := decode_pair_fields hf
  simp only [pairEqRaw, pairEq, decodeNat_of_decode he₁, decodeNat_of_decode he₂,
    decodeNat_of_decode hf₁, decodeNat_of_decode hf₂]

private theorem touchesRaw_eq {v e : List Bool} {a : ℕ} {p : ℕ × ℕ}
    (hv : bitDecode (α := ℕ) v = some a) (he : bitDecode e = some p) :
    touchesRaw v e = touches a p := by
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  simp only [touchesRaw, touches, decodeNat_of_decode hv, decodeNat_of_decode he₁,
    decodeNat_of_decode he₂]

private theorem belowRaw_eq {ρ σ : List Bool} {a b : VRec} (hρ : bitDecode ρ = some a)
    (hσ : bitDecode σ = some b) : belowRaw ρ σ = below a b := by
  obtain ⟨v, d, p, q⟩ := a
  obtain ⟨w, d', p', q'⟩ := b
  obtain ⟨hv, hρ₁⟩ := decode_pair_fields hρ
  obtain ⟨hd, hρ₂⟩ := decode_pair_fields hρ₁
  obtain ⟨hp, hq⟩ := decode_pair_fields hρ₂
  obtain ⟨hw, hσ₁⟩ := decode_pair_fields hσ
  obtain ⟨hd', -⟩ := decode_pair_fields hσ₁
  simp only [belowRaw, below, decodeNat_of_decode hv, decodeNat_of_decode hd,
    decodeNat_of_decode hp, decodeNat_of_decode hq, decodeNat_of_decode hw,
    decodeNat_of_decode hd']

private theorem keyLtRaw_eq (c : List Bool) {ρ σ : List Bool} {a b : VRec}
    (hρ : bitDecode ρ = some a) (hσ : bitDecode σ = some b) :
    keyLtRaw c ρ σ = decide (a.1 < b.1) := by
  simp only [keyLtRaw, decodeNat_of_decode (decode_pair_fields hρ).1,
    decodeNat_of_decode (decode_pair_fields hσ).1]

private theorem natLtRaw_eq (c : List Bool) {u v : List Bool} {a b : ℕ}
    (hu : bitDecode (α := ℕ) u = some a) (hv : bitDecode (α := ℕ) v = some b) :
    natLtRaw c u v = decide (a < b) := by
  simp only [natLtRaw, decodeNat_of_decode hu, decodeNat_of_decode hv]

private theorem recOkRaw_eq {Tw Rw ρ : List Bool} {T : List (ℕ × ℕ)} {R : List VRec} {a : VRec}
    (hT : bitDecode Tw = some T) (hR : bitDecode Rw = some R) (hρ : bitDecode ρ = some a) :
    recOkRaw (delimit Tw ++ Rw) ρ = recOk T R a := by
  obtain ⟨v, d, p, q⟩ := a
  obtain ⟨hv, hρ₁⟩ := decode_pair_fields hρ
  obtain ⟨-, hρ₂⟩ := decode_pair_fields hρ₁
  have hempty : (firstFrame ρ).isEmpty = decide (v = 0) := by
    rw [← decodeNat_of_decode hv, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq,
      decodeNat_eq_zero_iff]
  simp only [recOkRaw, recOk, firstFrame_delimit, afterFrame_delimit, hempty]
  rw [anyF_decode hT fun f e hf => pairEqRaw_eq hρ₂ hf,
    anyF_decode hR fun σ b hσ => belowRaw_eq hρ hσ]

private theorem leafOkRaw_eq {Tw vw : List Bool} {T : List (ℕ × ℕ)} {v : ℕ}
    (hT : bitDecode Tw = some T) (hv : bitDecode (α := ℕ) vw = some v) :
    leafOkRaw Tw vw = leafOk T v := by
  simp only [leafOkRaw, leafOk]
  rw [anyF_decode hT fun e p he => touchesRaw_eq hv he]
  congr 1
  refine allF_decode hT fun e p he => ?_
  simp only [leafRowRaw, firstFrame_delimit, afterFrame_delimit]
  refine allF_decode hT fun f q hf => ?_
  simp only [leafPairRaw, firstFrame_delimit, afterFrame_delimit, touchesRaw_eq hv he,
    touchesRaw_eq hv hf, pairEqRaw_eq he hf]

private theorem checkFields_eq {N E Kw C₁ C₂ Tw Rw Lw : List Bool} {n K : ℕ}
    {es c₁ c₂ T : List (ℕ × ℕ)} {R : List VRec} {L : List ℕ}
    (hN : bitDecode (α := ℕ) N = some n) (hE : bitDecode E = some es)
    (hK : bitDecode (α := ℕ) Kw = some K) (hC₁ : bitDecode C₁ = some c₁)
    (hC₂ : bitDecode C₂ = some c₂) (hT : bitDecode Tw = some T) (hR : bitDecode Rw = some R)
    (hL : bitDecode Lw = some L) :
    checkFields N E Kw C₁ C₂ Tw Rw Lw = check (n, es, K) (c₁, c₂, T, R, L) := by
  have hn := decodeNat_of_decode hN
  simp only [checkFields, check, gcCheck_eq hN hE hC₁, gcCheck_eq hN hT hC₂,
    frameCountEq_cons_nil hT, frameCountEq_decode hR, frameLt_cons_nil hL,
    decodeNat_of_decode hK, hn]
  rw [allF_decode hT fun e p he => (by
      simp only [inListRaw]
      exact anyF_decode hE fun f q hf => pairEqRaw_eq he hf),
    all2_decode hR (decode_shift hR (decode_sentinel N)) fun ρ σ a b hρ hσ =>
      keyLtRaw_eq [] hρ hσ,
    allF_decode hR fun ρ a hρ => recOkRaw_eq hT hR hρ,
    all2_decode hL (decode_shift hL hN) fun u v a b hu hv => natLtRaw_eq [] hu hv,
    allF_decode hL fun u a hu => leafOkRaw_eq hT hu, hn]
  have hLe : Lw.isEmpty = L.isEmpty := by
    obtain ⟨bs, hb, hm⟩ := blocks_of_decode' hL
    have hl := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
    have hxe := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, hxe, ← List.length_eq_zero_iff,
      ← List.length_eq_zero_iff (l := L), hl]
    cases bs with
    | nil => simp
    | cons b bs => simp
  rw [hLe]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MaximumLeafSpanningTreeInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨c₁, c₂, T, R, L⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hC₁, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hC₂, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hT, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hR, hL⟩ := decode_pair_fields hw₃
  exact checkFields_eq hN hE hK hC₁ hC₂ hT hR hL

private theorem verify_of_decode {x w : List Bool} {i : MaximumLeafSpanningTreeInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MaximumLeafSpanningTreeInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckFields {N E Kw C₁ C₂ Tw Rw Lw : List Bool → List Bool}
    (hN : IsPolyTime N) (hE : IsPolyTime E) (hK : IsPolyTime Kw) (hC₁ : IsPolyTime C₁)
    (hC₂ : IsPolyTime C₂) (hT : IsPolyTime Tw) (hR : IsPolyTime Rw) (hL : IsPolyTime Lw) :
    IsPolyTime fun s => checkFields (N s) (E s) (Kw s) (C₁ s) (C₂ s) (Tw s) (Rw s) (Lw s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF)) (polyNatEq (hF.comp hA) (hA.comp hA))
  have hIn : IsPolyTime fun s => inListRaw (firstFrame s) (afterFrame s) := polyAnyF hPair hA hF
  have hTouch : IsPolyTime fun s => touchesRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (hA.comp hF) hF) (polyNatEq (hA.comp hA) hF)
  have hBelow : IsPolyTime fun s => belowRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt ((hA.comp hA).comp hF) ((hF.comp hA).comp hF))
      (combine Bool.or
        (combine Bool.and (polyNatEq (((hF.comp hA).comp hA).comp hF) (hF.comp hF))
          (polyNatEq (((hF.comp hA).comp hA).comp hA) (hA.comp hF)))
        (combine Bool.and (polyNatEq (((hF.comp hA).comp hA).comp hF) (hA.comp hF))
          (polyNatEq (((hF.comp hA).comp hA).comp hA) (hF.comp hF))))
  have hRec : IsPolyTime fun s => recOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or ((hA.comp hF).comp polyIsEmpty)
      (combine Bool.and (polyAnyF hPair ((hA.comp hA).comp hA) (hF.comp hF))
        (polyAnyF hBelow hA (hF.comp hA)))
  have hLeafPair : IsPolyTime fun s => leafPairRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNotB (hF.comp hTouch))
        (polyNotB (combine Bool.or (polyNatEq (hA.comp hF) (hF.comp hF))
          (polyNatEq (hA.comp hA) (hF.comp hF)))))
      (combine Bool.and (polyNatEq ((hF.comp hA).comp hF) (hA.comp hF))
        (polyNatEq ((hF.comp hA).comp hA) (hA.comp hA)))
  have hLeafRow : IsPolyTime fun s => leafRowRaw (firstFrame s) (afterFrame s) :=
    polyAllF hLeafPair (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
      ((hF.comp hF).comp hD) hA) (hF.comp hA)
  have hLeaf : IsPolyTime fun s => leafOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF hTouch hA hF)
      (polyAllF hLeafRow (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
        (hA.comp hD) hF) hF)
  have hKey : IsPolyTime fun s => keyLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt ((hA.comp hF).comp hF) ((hA.comp hA).comp hF)
  have hNat : IsPolyTime fun s => natLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  have hApp := @Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
  have hConst := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hgc := GraphColoring.Verification.isPolyTime_gcCheck
  have g₁ := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (hApp (hApp (hN.comp hD) (hE.comp hD)) hN) hC₁).comp hgc
  have g₂ := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (hApp (hApp (hN.comp hD) (hT.comp hD)) hN) hC₂).comp hgc
  have hsub := polyAllF hIn hE hT
  have hcT := polyFrameCountEq hN (hApp (hConst (delimit [])) hT)
  have hcR := polyFrameCountEq hN hR
  have hascR := polyAll2 hKey (hConst []) hR
    (hApp (hR.comp hA) ((hApp (hN.comp hD) (hConst [false, false])).comp hD))
  have hrec := polyAllF hRec (hApp (hT.comp hD) hR) hR
  have hascL := combine Bool.or (hL.comp polyIsEmpty)
    (polyAll2 hNat (hConst []) hL (hApp (hL.comp hA) (hN.comp hD)))
  have hKL := polyFrameLt hK (hApp (hConst (delimit [])) hL)
  have hleaf := polyAllF hLeaf hT hL
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and g₁ g₂) hsub) hcT) hcR) hascR) hrec) hascL) hKL) hleaf

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyCheckFields (hX.comp hF) ((hX.comp hA).comp hF) ((hX.comp hA).comp hA) (hW.comp hF)
    ((hW.comp hA).comp hF) (((hW.comp hA).comp hA).comp hF)
    ((((hW.comp hA).comp hA).comp hA).comp hF) ((((hW.comp hA).comp hA).comp hA).comp hA)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hinst : PolyDecodable MaximumLeafSpanningTreeInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hpair)
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list hpair) (polyDecodable_prod (polyDecodable_list hpair)
      (polyDecodable_prod (polyDecodable_list hpair) (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
          polyDecodable_nat hpair))) (polyDecodable_list polyDecodable_nat))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-- **MAXIMUM LEAF SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maximumLeafSpanningTree_mem_NP :
    maximumLeafSpanningTreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaximumLeafSpanningTreeInstance) x with
  | none =>
    simp [maximumLeafSpanningTreeDec, hx, verify_of_decode_none_left hx]
  | some i =>
    obtain ⟨n, es, K⟩ := i
    simp only [maximumLeafSpanningTreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := check_complete hx hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using hlen
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree
