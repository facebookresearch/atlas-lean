/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
public import Mathlib.Combinatorics.SimpleGraph.Metric
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# MAXIMUM LEAF SPANNING TREE belongs to NP

A certificate for `(n, E, K)` consists of an edge list `T`, a list `R` of vertex records
`(v, d, a, b)` and a list `L` of leaves. The check on decoded values asks that

* `E` has no repeated edges, loops or reversed pairs and all endpoints are below `n`;
* `T` has no repeated edges, every edge of `T` is in `E`, and `T.length + 1 = n` (so `0 < n`);
* `R` has `n` records, with strictly increasing vertices below `n`, so each vertex has a record;
  the record of each vertex `v ≠ 0` has its edge in `T`, and that edge joins `v` to the vertex of
  some record of smaller depth. Following these edges, every vertex reaches `0` in the graph of `T`;
* `L` has at least `K` entries, strictly increasing and below `n`, each an endpoint of exactly one
  edge of `T`.

The edges of `T` in the order they appear in `E` then form a spanning tree with at least `K`
leaves. The verifier scans the supplied lists rather than enumerating the numbers below `n`.

`check_sound` proves that a passing certificate gives a well-formed feasible instance.
For a well-formed instance with a spanning tree having at least `K` leaves, `check_complete`
uses distances to `0` in the tree as depths to construct a passing certificate of at most
`32 (|x| + 1)²` bits, where `x` is the canonical instance encoding. The polynomial-time
check and these two results give NP membership by `mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_sublist
  length_le_length_bitEncode)

/-! ### The check on decoded instances -/

/-- A vertex record `(v, d, a, b)`: the vertex `v`, its depth `d` and its edge `(a, b)`. -/
abbrev VRec := ℕ × ℕ × ℕ × ℕ

/-- A candidate tree edge list, vertex records and a list of leaves. -/
private abbrev Certificate := List (ℕ × ℕ) × List VRec × List ℕ

/-- The vertex `v` is an endpoint of the edge `e`. -/
def touches (v : ℕ) (e : ℕ × ℕ) : Bool := decide (e.1 = v) || decide (e.2 = v)

/-- The record `σ` lies below the record `ρ`: it has smaller depth, and the edge of `ρ` joins the
vertices of `ρ` and `σ`. -/
private def below (ρ σ : VRec) : Bool :=
  decide (σ.2.1 < ρ.2.1) &&
    (decide (ρ.2.2.1 = ρ.1) && decide (ρ.2.2.2 = σ.1) ||
      decide (ρ.2.2.1 = σ.1) && decide (ρ.2.2.2 = ρ.1))

/-- The record `ρ` is that of the vertex `0`, or its edge lies in `T` and some record of `R` lies
below it. -/
private def recOk (T : List (ℕ × ℕ)) (R : List VRec) (ρ : VRec) : Bool :=
  decide (ρ.1 = 0) || (T.any (fun f => decide (ρ.2.2 = f)) && R.any (below ρ))

/-- The vertex `v` is an endpoint of some edge of `T`, and any two edges of `T` with endpoint `v`
are equal. -/
private def leafOk (T : List (ℕ × ℕ)) (v : ℕ) : Bool :=
  T.any (touches v) &&
    T.all fun e => T.all fun f => !touches v e || !touches v f || decide (e = f)

/-- The list `l` is nonempty, and its keys followed by the key of `s` increase strictly. -/
def ascending {α : Type} (key : α → ℕ) (l : List α) (s : α) : Bool :=
  decide (l.length = (l.tail ++ [s]).length) &&
    (l.zip (l.tail ++ [s])).all fun p => decide (key p.1 < key p.2)

/-- Check the input edges, candidate tree, vertex records and leaf count for `(n, E, K)`. -/
private def check (i : MaximumLeafSpanningTreeInstance) (c : Certificate) : Bool :=
  (decide (i.2.1.dedup = i.2.1) && i.2.1.all fun e =>
    decide (e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1)) &&
    decide (c.1.dedup = c.1) && c.1.all (fun e => decide (e ∈ i.2.1)) &&
    decide (c.1.length + 1 = i.1) && decide (c.2.1.length = i.1) &&
    ascending (·.1) c.2.1 (i.1, 0, 0, 0) && c.2.1.all (recOk c.1 c.2.1) &&
    (c.2.2.isEmpty || ascending id c.2.2 i.1) &&
    decide (i.2.2 < c.2.2.length + 1) && c.2.2.all (leafOk c.1)

/-- A list ascends towards `s` exactly when it is nonempty, its keys increase strictly, and they
stay below the key of `s`. -/
theorem ascending_iff {α : Type} {key : α → ℕ} {l : List α} {s : α} :
    ascending key l s = true ↔
      l ≠ [] ∧ (l.map key).Pairwise (· < ·) ∧ ∀ a ∈ l, key a < key s := by
  cases l with
  | nil => simp [ascending]
  | cons a t =>
    have hchain : ascending key (a :: t) s = true ↔
        ((a :: t ++ [s]).map key).IsChain (· < ·) := by
      rw [List.isChain_map, List.isChain_cons_append_singleton_iff_forall₂,
        List.forall₂_iff_zip]
      simp [ascending]
    rw [hchain, List.isChain_iff_pairwise, List.map_append, List.pairwise_append]
    simp only [List.forall_mem_map, List.mem_singleton, forall_eq]
    simp only [List.map_cons, List.map_nil, List.pairwise_singleton, true_and, ne_eq,
      reduceCtorEq, not_false_eq_true]

/-- `n` strictly increasing numbers below `n` include every number below `n`. -/
theorem mem_of_pairwise {l : List ℕ} {n : ℕ} (hp : l.Pairwise (· < ·))
    (hb : ∀ a ∈ l, a < n) (hl : l.length = n) {v : ℕ} (hv : v < n) : v ∈ l := by
  have hperm := (List.subperm_of_subset (hp.imp ne_of_lt) fun a ha =>
    List.mem_range.2 (hb a ha)).perm_of_length_le (by simp [hl])
  exact hperm.mem_iff.2 (List.mem_range.2 hv)

/-- **Soundness.** A passing certificate gives a well-formed instance whose graph has a spanning
tree with at least `K` leaves. -/
private theorem check_sound {i : MaximumLeafSpanningTreeInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MaximumLeafSpanningTreeFeasible i := by
  classical
  obtain ⟨n, es, K⟩ := i
  obtain ⟨T, R, L⟩ := c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.dedup_eq_self] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hTnd⟩, hTes⟩, hT⟩, hR⟩, hasc⟩, hrec⟩, hL⟩, hK⟩, hleaf⟩ := h
  have hn : 0 < n := by omega
  -- The edges of `es` that lie in `T`, in the order of `es`.
  set T' := es.filter fun e => decide (e ∈ T)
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
        · have he : (a, b) ∈ T := hef ▸ hf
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
    have hkey := (ascending_iff.1 hasc).2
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
      · simpa using (ascending_iff.1 ha).2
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
    simp only [leafOk, touches, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_true_eq,
      decide_eq_false_iff_not] at hok
    obtain ⟨⟨e, he, het⟩, huniq⟩ := hok
    refine ⟨e, ⟨(hmem e).2 he, het⟩, fun f hf => ?_⟩
    rcases huniq f ((hmem f).1 hf.1) e he with (h | h) | h
    · exact absurd hf.2 (not_or.2 h)
    · exact absurd het (not_or.2 h)
    · exact h

-- In a connected graph on `n` vertices, distances are below `n`.
theorem dist_lt_of_connected {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (u v : Fin n) : G.dist u v < n := by
  obtain ⟨p, hp, hlen⟩ := hG.exists_path_of_dist u v
  have := hp.length_lt
  rw [hlen, Fintype.card_fin] at this
  exact this

/-- If every entry of a list encodes in at most `B` bits, the list of framed entries encodes in
at most `2 * B + 1` bits per entry. -/
theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) {B : ℕ}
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
theorem length_encode_vrec_le (ρ : VRec) {M : ℕ} (h₁ : ρ.1 < M) (h₂ : ρ.2.1 < M)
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

/-- A well-formed instance with a spanning tree having at least `K` leaves has a passing
certificate of at most `32 (|x| + 1)²` bits for its canonical encoding `x`. -/
private theorem check_complete {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : WellFormed (n, es, K)) (hf : MaximumLeafSpanningTreeFeasible (n, es, K)) :
    ∃ c : Certificate, check (n, es, K) c = true ∧
      (bitEncode c).length ≤ 32 * ((bitEncode (n, es, K)).length + 1) ^ 2 := by
  classical
  obtain ⟨hn, hedges⟩ := hw
  obtain ⟨T, hTsub, hTnd, hTlen, hconn, leaves, hK, hleaves⟩ := hf
  dsimp only at hn hTlen hconn hK hleaves
  have hTes : ∀ e ∈ T, e ∈ es := fun e he => hTsub.subset he
  -- The records: depths are distances to `0`, and edges lead to a neighbour closer to `0`.
  set G := Cslib.Complexity.Karp.edgeGraph n T
  let r : Fin n := ⟨0, hn⟩
  let par : Fin n → Fin n := fun v =>
    if hv : v = r then r else Classical.choose (SimpleGraph.exists_parent hconn hv)
  have hpar : ∀ v, v ≠ r → G.Adj v (par v) ∧ G.dist r (par v) + 1 = G.dist r v := by
    intro v hv
    simp only [par, hv, ↓reduceDIte]
    exact Classical.choose_spec (SimpleGraph.exists_parent hconn hv)
  let edge : Fin n → ℕ × ℕ := fun v =>
    if ((v : ℕ), (par v : ℕ)) ∈ T then ((v : ℕ), (par v : ℕ)) else ((par v : ℕ), (v : ℕ))
  let recOf : ℕ → VRec := fun v =>
    if hv : v < n then (v, G.dist r ⟨v, hv⟩, (edge ⟨v, hv⟩).1, (edge ⟨v, hv⟩).2) else (v, 0, 0, 0)
  have hrecOf : ∀ v : Fin n,
      recOf v = ((v : ℕ), G.dist r v, (edge v).1, (edge v).2) := by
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
  refine ⟨(T, R, L), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.dedup_eq_self]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hedges, hTnd⟩, hTes⟩, by omega⟩, by simp [R]⟩, ?_⟩, ?_⟩, ?_⟩, by omega⟩, ?_⟩
    · refine ascending_iff.2 ⟨by simp [R]; omega, ?_, ?_⟩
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
      refine ⟨⟨_, hedge, rfl⟩, recOf (par ⟨v, hvn⟩), ?_, ?_⟩
      · exact List.mem_map.2 ⟨_, List.mem_range.2 (par ⟨v, hvn⟩).2, rfl⟩
      · rw [hrecOf]
        simp only [below, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨by omega, ?_⟩
        simp only [edge]
        split
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    · by_cases hL0 : L = []
      · exact Or.inl (by simp [hL0])
      · exact Or.inr (ascending_iff.2
          ⟨hL0, by simpa using (List.pairwise_lt_range).filter _, hLlt⟩)
    · intro v hv
      obtain ⟨hvn, -, hvl⟩ : ∃ h : v < n, v < n ∧ (⟨v, h⟩ : Fin n) ∈ leaves := by
        simpa [L] using hv
      obtain ⟨e, ⟨he, het⟩, huniq⟩ := hleaves _ hvl
      simp only [leafOk, touches, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_true_eq,
        decide_eq_false_iff_not]
      refine ⟨⟨e, he, het⟩, fun f hf g hg => ?_⟩
      by_cases hft : f.1 = v ∨ f.2 = v
      · by_cases hgt : g.1 = v ∨ g.2 = v
        · exact Or.inr ((huniq f ⟨hf, hft⟩).trans (huniq g ⟨hg, hgt⟩).symm)
        · exact Or.inl (Or.inr (not_or.1 hgt))
      · exact Or.inl (Or.inl (not_or.1 hft))
  · -- Bound the encoding of the particular triple just constructed.
    have hT : (bitEncode T).length ≤ (bitEncode es).length := length_bitEncode_sublist hTsub
    have hes : (bitEncode es).length + 1 ≤ (bitEncode (n, es, K)).length := by
      simp only [length_bitEncode_prod]
      omega
    have hn' : n ≤ (bitEncode (n, es, K)).length := by
      have := hTsub.length_le.trans (length_le_length_bitEncode es)
      omega
    have hLl : L.length ≤ n := by
      rw [hLcard]
      simpa using leaves.card_le_univ
    have hR : (bitEncode R).length ≤ R.length * (2 * (7 * n + 3) + 1) := by
      refine length_encode_list_le R fun ρ hρ => ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hρ
      have hvn := List.mem_range.1 hv
      rw [show recOf v = recOf (⟨v, hvn⟩ : Fin n) from rfl, hrecOf]
      refine length_encode_vrec_le _ hvn (dist_lt_of_connected hconn _ _) ?_ ?_ <;>
      · simp only [edge]
        split <;> simp [hvn]
    have hL := bounded_nat_list_encode_length_le L n hLl hLlt
    rw [show R.length = n by simp [R]] at hR
    rw [length_bitEncode_prod, length_bitEncode_prod (R, L)]
    nlinarith only [hT, hR, hL, hes, hn', Nat.pow_le_pow_left hn' 2]

/-! ### Raw encoding operations used by other verifiers -/

/-- The GRAPH COLORING instance `(n, E, n)` read off raw `n` and `E`. -/
def gcInst (N E : List Bool) : List Bool := delimit N ++ delimit E ++ N

/-- Compare the decoded natural numbers in the first frame and remaining bits of each string. -/
def pairEqRaw (e f : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame f)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame f))

/-- Test whether `es` is a sequence of frames with some payload matching `e` by `pairEqRaw`. -/
def inListRaw (es e : List Bool) : Bool := anyF pairEqRaw e es

/-- Test strict increase of the first fields of two raw vertex records, ignoring the context. -/
def keyLtRaw (_c ρ σ : List Bool) : Bool :=
  decide (decodeNat (firstFrame ρ) < decodeNat (firstFrame σ))

/-- Two numbers increase, read on `delimit c ++ delimit a ++ b`. -/
def natLtRaw (_c a b : List Bool) : Bool := decide (decodeNat a < decodeNat b)

/-- The raw record `(n, 0, 0, 0)` of a raw `n`, placed after the last record. -/
def sentinel (N : List Bool) : List Bool := delimit N ++ [false, false]

/-- If `E` decodes to `es`, `gcInst N E` decodes to `(decodeNat N, es, decodeNat N)`. -/
theorem decode_gcInst (N E : List Bool) {es : List (ℕ × ℕ)}
    (hE : bitDecode (α := List (ℕ × ℕ)) E = some es) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (gcInst N E) =
      some (decodeNat N, es, decodeNat N) := by
  simp only [gcInst, List.append_assoc,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, GraphColoring.Verification.Top.decode_nat, hE, Option.map_some]

/-- The raw GRAPH COLORING check on `gcInst` agrees with the decoded check using as many
colors as vertices. -/
theorem gcCheck_eq {N E C : List Bool} {n : ℕ} {es cs : List (ℕ × ℕ)}
    (hN : bitDecode (α := ℕ) N = some n) (hE : bitDecode E = some es)
    (hC : bitDecode C = some cs) :
    GraphColoring.Verification.gcCheck (gcInst N E) C =
      GraphColoring.Verification.ok n n es cs := by
  rw [GraphColoring.Verification.gcCheck, decode_gcInst N E hE, hC, Option.some.inj hN]

/-- If `x` decodes to the list `as` and `s` decodes to `b`, then `x` with its first frame dropped,
followed by the frame of `s`, decodes to `as.tail ++ [b]`. -/
theorem decode_shift {α : Type} [BitstringEncoding α] {x s : List Bool} {as : List α}
    {b : α} (hx : bitDecode (α := List α) x = some as) (hs : bitDecode (α := α) s = some b) :
    bitDecode (α := List α) (afterFrame x ++ delimit s) = some (as.tail ++ [b]) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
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

/-- The sentinel decodes to a vertex record with the supplied key and three zero fields. -/
theorem decode_sentinel (N : List Bool) :
    bitDecode (α := VRec) (sentinel N) = some (decodeNat N, 0, 0, 0) := by
  rw [sentinel, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  rfl

/-- Prepending an empty frame increases the number of frames of a decoded list by one. -/
theorem frameCountEq_cons_nil {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) (d : List Bool) :
    frameCountEq d (delimit [] ++ x) = decide (as.length + 1 = decodeNat d) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hl := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
  simp [frameCountEq, Cslib.Complexity.PolynomialEncoding.blocks_delimit, hb, hl]

/-- When both inputs decode to pairs of naturals, `pairEqRaw` decides their equality. -/
theorem pairEqRaw_eq {e f : List Bool} {p q : ℕ × ℕ} (he : bitDecode e = some p)
    (hf : bitDecode f = some q) : pairEqRaw e f = decide (p = q) := by
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  obtain ⟨hf₁, hf₂⟩ := decode_pair_fields hf
  simp only [pairEqRaw, Option.some.inj he₁, Option.some.inj he₂, Option.some.inj hf₁,
    Option.some.inj hf₂, Prod.ext_iff, Bool.decide_and]

/-- The key comparison on raw records tests strict order of the decoded vertex numbers. -/
theorem keyLtRaw_eq (c : List Bool) {ρ σ : List Bool} {a b : VRec}
    (hρ : bitDecode ρ = some a) (hσ : bitDecode σ = some b) :
    keyLtRaw c ρ σ = decide (a.1 < b.1) := by
  simp only [keyLtRaw, Option.some.inj (decode_pair_fields hρ).1,
    Option.some.inj (decode_pair_fields hσ).1]

theorem natLtRaw_eq (c : List Bool) {u v : List Bool} {a b : ℕ}
    (hu : bitDecode (α := ℕ) u = some a) (hv : bitDecode (α := ℕ) v = some b) :
    natLtRaw c u v = decide (a < b) := by
  simp only [natLtRaw, Option.some.inj hu, Option.some.inj hv]

/-! ### Polynomial-time verification on decoded values -/

attribute [local fun_prop] PolyRaw.zip

/-- The check on a decoded instance and a candidate certificate is raw polynomial-time. -/
private theorem polyCheck :
    PolyRaw (fun z : MaximumLeafSpanningTreeInstance × Certificate => check z.1 z.2) := by
  unfold check ascending recOk below leafOk touches
  simp only [id_eq, ← List.drop_one, Bool.decide_and, ne_eq, decide_not]
  fun_prop

/-- **MAXIMUM LEAF SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maximumLeafSpanningTree_mem_NP :
    maximumLeafSpanningTreeDec ∈ Cslib.Complexity.NP := by
  classical
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have cr := polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat cp)
  have dr := polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat dp)
  refine mem_NP_of_polyRaw (α := MaximumLeafSpanningTreeInstance) (β := Certificate)
    (P := fun i => WellFormed i ∧ MaximumLeafSpanningTreeFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list cp)
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list dp)
      polyDecodable_nat))
    (polyCanonical_prod (polyCanonical_list cp) (polyCanonical_prod (polyCanonical_list cr)
      (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod (polyDecodable_list dp) (polyDecodable_prod (polyDecodable_list dr)
      (polyDecodable_list polyDecodable_nat)))
    ?_ polyCheck (fun _ _ h => check_sound h) (Polynomial.C 32 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := MaximumLeafSpanningTreeInstance) x <;>
      simp [maximumLeafSpanningTreeDec, hx]
  · rintro ⟨n, es, K⟩ ⟨hw, hf⟩
    simpa using check_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree
