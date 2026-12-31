/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM K-CONNECTED SUBGRAPH belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT31] MINIMUM K-CONNECTED
SUBGRAPH (not read; unverified).
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MathlibExt.Combinatorics.SimpleGraph.Menger.Global

/-!
# MINIMUM K-CONNECTED SUBGRAPH belongs to NP

An instance `(n, es, K, B)` is well-formed and feasible iff `es` encodes a simple graph on
`Fin n` with `0 < K ≤ n` and `0 < B ≤ es.length`, and some spanning subgraph `H ≤ Graph (n, es)`
has at most `B` edges and stays connected after removing any fewer than `K` vertices.

A certificate `(E, P)` consists of an edge list `E`, for `H`, and a list `P` of entries
`(s, t, ps)`, where `ps` is a list of vertex lists. The test `check` asks that the instance is
well-formed with `n ≤ es.length + 1`, that `E` has at most `B` entries, all in `es`, and that any
two distinct vertices `s`, `t` below `n` are adjacent in `E` or have an entry `(s, t, ps)` in `P`
such that `ps` has at least `K` lists, each starting with `s`, containing `t` and with consecutive
entries adjacent in `E`, and any two of them share no vertex other than `s` and `t`.

* Soundness: let fewer than `K` vertices be removed, but not `s` or `t`. A removed vertex is on at
  most one of the lists of an entry `(s, t, ps)`, so one of the lists avoids all removed vertices
  and joins `s` to `t`.
* Completeness: for feasible `H` the empty cut shows that `H` is connected, so `n ≤ es.length + 1`.
  A vertex cut between distinct nonadjacent `s` and `t` has at least `K` vertices, so the vertex
  form of Menger's theorem (`menger_vertex_max_min` in
  `MathlibExt.Combinatorics.Graph.MengerVertex`) gives `K` internally vertex-disjoint paths.

Problem definition: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT31] MINIMUM K-CONNECTED SUBGRAPH
(not read; unverified). Membership in NP is proved here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraph

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (PolyDecodable polyDecodable_nat polyDecodable_prod polyDecodable_list)
open Cslib.Complexity.Karp (edgeGraph)
open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted (menger_vertex_max_min
  isSTVertexCut_iff_walkSeparator)

/-! ### The check -/

/-- The certificate `(E, P)`: the edge list `E` of a subgraph, and entries `(s, t, ps)` with a list
`ps` of vertex lists for the vertices `s` and `t`. -/
private abbrev Certificate := List (ℕ × ℕ) × List (ℕ × ℕ × List (List ℕ))

private instance instDecidableWellFormed (i : MinimumKConnectedSubgraphInstance) :
    Decidable (WellFormed i) := by
  unfold WellFormed
  infer_instance

/-- Whether `(u, v)` or `(v, u)` occurs in the edge list `E`. -/
private def adjIn (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  decide ((u, v) ∈ E) || decide ((v, u) ∈ E)

/-- Whether `ps` has at least `K` lists, each with first entry `s`, containing `t` and with
consecutive entries adjacent in `E`, and any two lists at different positions of `ps` share no
entry other than `s` and `t`. -/
private def pathsOk (K : ℕ) (E : List (ℕ × ℕ)) (s t : ℕ) (ps : List (List ℕ)) : Bool :=
  decide (K ≤ ps.length) &&
    ps.all (fun p => decide (p.headD 0 = s) && decide (t ∈ p) &&
      (p.zip p.tail).all fun e => adjIn E e.1 e.2) &&
    decide (ps.Pairwise fun p q =>
      (p.all fun u => decide (u = s) || decide (u = t) || !decide (u ∈ q)) = true)

/-- The check of a certificate `(E, P)` against an instance `(n, es, K, B)`: the instance is
well-formed, `n ≤ es.length + 1`, `E` has at most `B` entries, all in `es`, and any two distinct
`s`, `t` below `n` are adjacent in `E` or have an entry `(s, t, ps)` in `P` such that `ps` passes
`pathsOk` for `K`, `E`, `s` and `t`. -/
private def check (z : MinimumKConnectedSubgraphInstance × Certificate) : Bool :=
  decide (WellFormed z.1) && decide (z.1.1 ≤ z.1.2.1.length + 1) &&
    decide (z.2.1.length ≤ z.1.2.2.2) && z.2.1.all (fun e => decide (e ∈ z.1.2.1)) &&
    ((List.range (z.1.2.1.length + 1)).take z.1.1).all fun s =>
      ((List.range (z.1.2.1.length + 1)).take z.1.1).all fun t =>
        decide (s = t) || adjIn z.2.1 s t || z.2.2.any fun q =>
          decide (q.1 = s) && decide (q.2.1 = t) && pathsOk z.1.2.2.1 z.2.1 s t q.2.2

/-! ### The check is polynomial-time -/

section PolyTime

attribute [local fun_prop] PolyRaw.le

variable {α : Type} [BitstringEncoding α]

private theorem polyWellFormed :
    PolyRaw fun i : MinimumKConnectedSubgraphInstance => decide (WellFormed i) := by
  have h : PolyRaw fun i : MinimumKConnectedSubgraphInstance =>
      decide (i.2.1.dedup = i.2.1) && i.2.1.all (fun e => decide (e.1 < i.1) &&
        decide (e.2 < i.1) && !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ i.2.1)) &&
      decide (0 < i.2.2.1) && decide (i.2.2.1 ≤ i.1) && decide (0 < i.2.2.2) &&
      decide (i.2.2.2 ≤ i.2.1.length) := by fun_prop
  refine h.congr fun i => ?_
  rw [Bool.eq_iff_iff]
  simp [WellFormed, List.dedup_eq_self, and_assoc]

private theorem polyPathsOk {K s t : α → ℕ} {E : α → List (ℕ × ℕ)} {ps : α → List (List ℕ)}
    (hK : PolyRaw K) (hE : PolyRaw E) (hs : PolyRaw s) (ht : PolyRaw t) (hps : PolyRaw ps) :
    PolyRaw fun a => pathsOk (K a) (E a) (s a) (t a) (ps a) := by
  have hz : PolyRaw fun p : List ℕ => p.zip p.tail :=
    (PolyRaw.id.pair PolyRaw.tail).comp PolyRaw.zip
  have hz' : PolyRaw fun a : α × List ℕ => a.2.zip a.2.tail := PolyRaw.snd.comp hz
  have hd := PolyRaw.listPairwise (R := fun a p q =>
    p.all fun u => decide (u = s a) || decide (u = t a) || !decide (u ∈ q)) hps (by fun_prop)
  unfold pathsOk adjIn
  fun_prop

attribute [local fun_prop] polyPathsOk in
private theorem polyCheck : PolyRaw check := by
  have h : PolyRaw fun z : MinimumKConnectedSubgraphInstance × Certificate =>
      decide (WellFormed z.1) := PolyRaw.fst.comp polyWellFormed
  unfold check adjIn
  simp only [List.range_succ]
  fun_prop

end PolyTime

/-! ### Edge lists as subgraphs -/

private theorem adj_iff_adjIn {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 ≠ e.2) {u v : Fin n} :
    (edgeGraph n E).Adj u v ↔ adjIn E u v = true := by
  simp only [edgeGraph, SimpleGraph.fromRel_adj, adjIn, Bool.or_eq_true, decide_eq_true_eq]
  refine and_iff_right_of_imp ?_
  rintro (h | h) rfl <;> exact hE _ h rfl

/-- If the entries of `E` are pairs of distinct numbers below `n`, then the number of edges of its
graph is the number of distinct unordered pairs in `E`. -/
private theorem ncard_edgeSet {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (edgeGraph n E).edgeSet.ncard = (E.map fun e => s(e.1, e.2)).toFinset.card := by
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective),
    ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Set.mem_image, List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨-, h | h⟩ := he
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := hE e he
    exact ⟨s(⟨e.1, h₁⟩, ⟨e.2, h₂⟩), ⟨fun h => h₃ (congrArg Fin.val h), Or.inl he⟩, rfl⟩

/-! ### Soundness -/

/-- Let the entries of `E` be pairs of distinct numbers below `n`, and let `S` be a set of vertices.
If consecutive entries of `a :: l` are adjacent in `E` and no entry is in `S`, then every vertex
`t ∉ S` in `a :: l` is reachable from `a` in the graph of `E` without the vertices of `S`. -/
private theorem reachable_of_chain {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {S : Finset (Fin n)} {t : Fin n} (ht : t ∉ S) :
    ∀ (l : List ℕ) (a : Fin n) (ha : a ∉ S), (∀ v ∈ S, (v : ℕ) ∉ l) →
      (∀ e ∈ (a.val :: l).zip l, adjIn E e.1 e.2 = true) → (t : ℕ) ∈ a.val :: l →
      ((edgeGraph n E).induce (S : Set (Fin n))ᶜ).Reachable ⟨a, ha⟩ ⟨t, ht⟩
  | [], a, _, _, _, hm => by
    obtain rfl : t = a := Fin.ext (List.mem_singleton.1 hm)
    exact .rfl
  | b :: l, a, ha, hS, hl, hm => by
    have hab : adjIn E a b = true := hl (a.val, b) (by simp)
    have hb : b < n := by
      simp only [adjIn, Bool.or_eq_true, decide_eq_true_eq] at hab
      exact hab.elim (fun h => (hE _ h).2.1) fun h => (hE _ h).1
    have hbS : (⟨b, hb⟩ : Fin n) ∉ S := fun h => hS _ h (by simp)
    rcases List.mem_cons.1 hm with h | h
    · obtain rfl : t = a := Fin.ext h
      exact .rfl
    · have hadj : (edgeGraph n E).Adj a ⟨b, hb⟩ :=
        (adj_iff_adjIn fun e he => (hE e he).2.2).2 hab
      exact (SimpleGraph.Adj.reachable (G := (edgeGraph n E).induce (S : Set (Fin n))ᶜ)
        (u := ⟨a, ha⟩) (v := ⟨⟨b, hb⟩, hbS⟩) hadj).trans
          (reachable_of_chain hE ht l ⟨b, hb⟩ hbS (fun v hv h => hS v hv (by simp [h]))
            (fun e he => hl e (List.mem_cons_of_mem _ he)) h)

private theorem check_sound (i : MinimumKConnectedSubgraphInstance) (c : Certificate)
    (h : check (i, c) = true) : WellFormed i ∧ MinimumKConnectedSubgraphFeasible i := by
  obtain ⟨n, es, K, B⟩ := i
  obtain ⟨E, P⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.take_range,
    List.mem_range, Bool.or_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hw, hn⟩, hEB⟩, hEs⟩, hP⟩ := h
  rw [min_eq_left hn] at hP
  have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
    have h := hw.1.2 e (hEs e he)
    ⟨h.1, h.2.1, h.2.2.1⟩
  refine ⟨hw, edgeGraph n E, fun u v huv => ⟨huv.1, huv.2.imp (hEs _) (hEs _)⟩, ?_, fun S hS => ?_⟩
  · rw [ncard_edgeSet hE]
    exact ((List.toFinset_card_le _).trans_eq (List.length_map _)).trans hEB
  dsimp only at hS
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := S) (t := Finset.univ) (by simpa using hS.trans_le hw.2.2.1)
  have : Nonempty ((S : Set (Fin n))ᶜ : Set (Fin n)) := ⟨⟨x, hx⟩⟩
  refine ⟨fun ⟨s, hs⟩ ⟨t, ht⟩ => ?_⟩
  rcases hP s s.isLt t t.isLt with (h | h) | ⟨⟨s', t', ps⟩, -, ⟨rfl, rfl⟩, h⟩
  · obtain rfl : s = t := Fin.ext h
    exact .rfl
  · exact SimpleGraph.Adj.reachable (G := (edgeGraph n E).induce (S : Set (Fin n))ᶜ)
      ((adj_iff_adjIn (E := E) fun e he => (hE e he).2.2).2 h)
  simp only [pathsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨hK, hps⟩, hdisj⟩ := h
  -- One of the lists avoids `S`, because a vertex of `S` is on at most one of them.
  obtain ⟨p, hp, hpS⟩ : ∃ p ∈ ps, ∀ v ∈ S, (v : ℕ) ∉ p := by
    by_contra! hcon
    choose f hfS hf using fun r : Fin ps.length => hcon _ (List.get_mem ps r)
    have hf' (a b : Fin ps.length) (hab : a < b) : f a ≠ f b := fun he => by
      rcases List.pairwise_iff_get.1 hdisj a b hab _ (hf a) with (h | h) | h
      · exact hs (Fin.ext h ▸ hfS a)
      · exact ht (Fin.ext h ▸ hfS a)
      · exact h (he ▸ hf b)
    have hinj : Function.Injective f := fun a b he => by
      rcases lt_trichotomy a b with h | h | h
      exacts [(hf' a b h he).elim, h, (hf' b a h he.symm).elim]
    have := Finset.card_le_card_of_injOn (s := Finset.univ) f (fun r _ => hfS r) hinj.injOn
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨⟨hps₁, htp⟩, hpE⟩ := hps p hp
  cases p with
  | nil => simp at htp
  | cons a l =>
    obtain rfl : a = s := hps₁
    exact reachable_of_chain hE ht l s hs (fun v hv h => hpS v hv (by simp [h])) hpE htp

/-! ### Completeness -/

/-- If a graph `H` on `n` vertices stays connected after removing any fewer than `K` vertices and
adjacent vertices of `H` are adjacent in the edge list `E`, then any two distinct vertices that are
not adjacent in `H` have a list of `K` vertex lists that passes `pathsOk`, each of length at most
`n` and with entries below `n`. -/
private theorem exists_paths {n K : ℕ} {E : List (ℕ × ℕ)} {H : SimpleGraph (Fin n)}
    (hH : ∀ u v : Fin n, H.Adj u v → adjIn E u v = true)
    (hc : ∀ S : Finset (Fin n), S.card < K → (H.induce (S : Set (Fin n))ᶜ).Connected)
    {s t : Fin n} (hst : s ≠ t) (hadj : ¬ H.Adj s t) :
    ∃ ps : List (List ℕ), pathsOk K E s t ps = true ∧ ps.length = K ∧
      ∀ p ∈ ps, p.length ≤ n ∧ ∀ u ∈ p, u < n := by
  classical
  obtain ⟨k, P, C, hP, hC, rfl, -⟩ := menger_vertex_max_min s t hst hadj
  have hk : K ≤ C.card := by
    by_contra! h
    obtain ⟨hs, ht, hC⟩ := (isSTVertexCut_iff_walkSeparator H s t C).1 hC
    obtain ⟨p⟩ := (hc C h).preconnected ⟨s, hs⟩ ⟨t, ht⟩
    obtain ⟨v, hv, hvC⟩ := hC (p.map (SimpleGraph.Embedding.induce _).toHom)
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 (SimpleGraph.Walk.support_map _ p ▸ hv)
    exact u.2 hvC
  let f (r : Fin K) : List ℕ := (P (r.castLE hk)).1.support.map Fin.val
  refine ⟨(List.finRange K).map f, ?_, by simp, ?_⟩
  · simp only [pathsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, List.forall_mem_map]
    refine ⟨⟨by simp, fun r _ => ⟨⟨?_, List.mem_map_of_mem (SimpleGraph.Walk.end_mem_support _)⟩,
      ?_⟩⟩, List.pairwise_map.2 ((List.nodup_finRange K).imp fun {a b} hab u hu => ?_)⟩
    · simp only [f]
      rw [← SimpleGraph.Walk.cons_tail_support]
      rfl
    · have hch := (P (r.castLE hk)).1.isChain_adj_support
      simp only [f]
      generalize (P (r.castLE hk)).1.support = l at hch
      induction l with
      | nil => simp
      | cons a l ih =>
        cases l with
        | nil => simp
        | cons b l =>
          rw [List.isChain_cons_cons] at hch
          intro e he
          rcases List.mem_cons.1 he with rfl | he
          exacts [hH a b hch.1, ih hch.2 e he]
    · by_contra! h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      obtain ⟨w, hw, he⟩ := List.mem_map.1 h.2
      obtain rfl := Fin.ext he
      rcases hP _ _ (fun h => hab (Fin.castLE_injective hk h)) w hv hw with rfl | rfl
      exacts [h.1.1 rfl, h.1.2 rfl]
  · simp only [List.forall_mem_map, f, List.length_map]
    exact fun r _ => ⟨by simpa using (P (r.castLE hk)).2.support_nodup.length_le_card,
      fun u _ => u.isLt⟩

/-- The length bound for the certificate that `check_complete` builds: if `E` is a sublist of
`es`, `n ≤ es.length + 1`, `K ≤ n`, and every `q s t` has at most `K` entries, each a list of at
most `n` numbers below `n`, then the certificate with edge list `E` and the entries `(s, t, q s t)`
for `s`, `t` below `n` has an encoding of length at most `64 (N + 1) ^ 5`, where `N` is the length
of the encoding of the instance `(n, es, K, B)`. -/
private theorem length_encode_certificate_le {n K B : ℕ} {es E : List (ℕ × ℕ)}
    (hE : E.Sublist es) (hn : n ≤ es.length + 1) (hK : K ≤ n) {q : ℕ → ℕ → List (List ℕ)}
    (hq : ∀ s t, (q s t).length ≤ K ∧ ∀ p ∈ q s t, p.length ≤ n ∧ ∀ u ∈ p, u < n) :
    (bitEncode ((E, (List.range n ×ˢ List.range n).map fun r => (r.1, r.2, q r.1 r.2)) :
      Certificate)).length ≤
      64 * ((bitEncode ((n, es, K, B) : MinimumKConnectedSubgraphInstance)).length + 1) ^ 5 := by
  obtain ⟨X, hX⟩ : ∃ X, X =
    (bitEncode ((n, es, K, B) : MinimumKConnectedSubgraphInstance)).length + 1 := ⟨_, rfl⟩
  rw [← hX]
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit] at hX ⊢
  have hes := PolyRaw.length_le_encode_list es
  have hnat {a : ℕ} (ha : a < n) : (bitEncode a).length ≤ X := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.2 Nat.lt_two_pow_self).trans (by omega : a ≤ X)
  have hnX : n ≤ X := by omega
  have h₁ : (bitEncode E).length ≤ X * (2 * X + 1) :=
    (PolyRaw.length_encode_list_le E X fun e he =>
      (PolyRaw.length_encode_mem_le (hE.subset he)).trans (by omega)).trans
        (Nat.mul_le_mul_right _ (hE.length_le.trans (by omega)))
  have h₂ : ∀ s t, ∀ p ∈ q s t, (bitEncode p).length ≤ X * (2 * X + 1) := fun s t p hp =>
    (PolyRaw.length_encode_list_le p X fun u hu => hnat ((hq s t).2 p hp |>.2 u hu)).trans
      (Nat.mul_le_mul_right _ (((hq s t).2 p hp).1.trans hnX))
  have h₃ s t := (PolyRaw.length_encode_list_le (q s t) _ (h₂ s t)).trans
    (Nat.mul_le_mul_right _ ((hq s t).1.trans (hK.trans hnX)))
  have h₄ := PolyRaw.length_encode_list_le
    ((List.range n ×ˢ List.range n).map fun r => (r.1, r.2, q r.1 r.2))
    (4 * X + 2 + X * (2 * (X * (2 * X + 1)) + 1)) fun e he => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
      have hr := List.mem_product.1 hr
      have a₁ := hnat (List.mem_range.1 hr.1)
      have a₂ := hnat (List.mem_range.1 hr.2)
      have a₃ := h₃ r.1 r.2
      simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
      omega
  rw [List.length_map, List.length_product, List.length_range] at h₄
  replace h₄ := h₄.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hnX hnX))
  obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h₁) 1) h₄).trans ?_
  ring_nf
  omega

/-- A well-formed feasible instance has a certificate that passes `check` and whose encoding has
length at most `64 (N + 1) ^ 5`, where `N` is the length of the encoding of the instance. -/
private theorem check_complete {i : MinimumKConnectedSubgraphInstance} (hw : WellFormed i)
    (hf : MinimumKConnectedSubgraphFeasible i) : ∃ c : Certificate, check (i, c) = true ∧
      (bitEncode c).length ≤ 64 * ((bitEncode i).length + 1) ^ 5 := by
  classical
  obtain ⟨n, es, K, B⟩ := i
  obtain ⟨H, hH, hB, hc⟩ := hf
  have hw' := hw
  obtain ⟨⟨hnd, hes⟩, hK, hKn, -, hBes⟩ := hw'
  dsimp only at hnd hes hK hKn hBes hB hc
  -- The edges of `H` in the order of `es`.
  obtain ⟨E, hEdef⟩ : ∃ E, E = es.filter fun e => ∃ u v : Fin n, H.Adj u v ∧ e = (u.1, v.1) :=
    ⟨_, rfl⟩
  have hsub : E.Sublist es := hEdef ▸ List.filter_sublist
  have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
    have h := hes e (hsub.subset he)
    ⟨h.1, h.2.1, h.2.2.1⟩
  have hHE : edgeGraph n E = H := by
    ext u v
    have hm (a b : Fin n) : (a.1, b.1) ∈ E ↔ (a.1, b.1) ∈ es ∧ H.Adj a b := by
      simp only [hEdef, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq, Fin.val_inj]
      exact and_congr_right fun _ => ⟨fun ⟨_, _, h, h₁, h₂⟩ => h₁ ▸ h₂ ▸ h,
        fun h => ⟨a, b, h, rfl, rfl⟩⟩
    simp only [edgeGraph, SimpleGraph.fromRel_adj, hm]
    refine ⟨fun ⟨_, h⟩ => h.elim And.right fun h => h.2.symm, fun h => ?_⟩
    obtain ⟨h₁, h₂⟩ := hH h
    exact ⟨h₁, h₂.imp (⟨·, h⟩) (⟨·, h.symm⟩)⟩
  have hEB : E.length ≤ B := by
    have hinj : (E.map fun e => s(e.1, e.2)).Nodup :=
      (hnd.sublist hsub).map_on fun a ha b hb hab => by
        rcases Sym2.eq_iff.1 hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Prod.ext h₁ h₂
        · have : (a.2, a.1) = b := Prod.ext h₂ h₁
          exact ((hes a (hsub.subset ha)).2.2.2 (this ▸ hsub.subset hb)).elim
    rw [← hHE, ncard_edgeSet hE, List.toFinset_card_of_nodup hinj, List.length_map] at hB
    exact hB
  -- `H` is connected, so it has at least `n - 1` edges.
  have hn : n ≤ es.length + 1 := by
    have h := hc ∅ (by simpa using hK)
    rw [Finset.coe_empty, Set.compl_empty] at h
    have h := (H.induceUnivIso.connected_iff.1 h).card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at h
    omega
  have hadj (u v : Fin n) : H.Adj u v ↔ adjIn E u v = true :=
    hHE ▸ adj_iff_adjIn fun e he => (hE e he).2.2
  have hps (s t : ℕ) : ∃ ps : List (List ℕ), (s < n → t < n → s ≠ t → adjIn E s t = false →
      pathsOk K E s t ps = true) ∧ ps.length ≤ K ∧ ∀ p ∈ ps, p.length ≤ n ∧ ∀ u ∈ p, u < n := by
    by_cases h : ∃ (hs : s < n) (ht : t < n), s ≠ t ∧ adjIn E s t = false
    · obtain ⟨hs, ht, hst, hE⟩ := h
      obtain ⟨ps, h₁, h₂, h₃⟩ := exists_paths (s := ⟨s, hs⟩) (t := ⟨t, ht⟩)
        (fun u v => (hadj u v).1) hc (fun h => hst (congrArg Fin.val h)) (by simp [hadj, hE])
      exact ⟨ps, fun _ _ _ _ => h₁, h₂.le, h₃⟩
    · exact ⟨[], fun hs ht hst hE => (h ⟨hs, ht, hst, hE⟩).elim, by simp, by simp⟩
  choose q hq hq' using hps
  refine ⟨(E, (List.range n ×ˢ List.range n).map fun r => (r.1, r.2, q r.1 r.2)), ?_,
    length_encode_certificate_le hsub hn hKn hq'⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.take_range,
    min_eq_left hn, List.mem_range, Bool.or_eq_true, List.any_eq_true]
  refine ⟨⟨⟨⟨hw, hn⟩, hEB⟩, fun e he => hsub.subset he⟩, fun s hs t ht => ?_⟩
  by_cases hst : s = t
  · exact .inl (.inl hst)
  cases h : adjIn E s t with
  | true => exact .inl (.inr rfl)
  | false =>
    exact .inr ⟨_, List.mem_map.2 ⟨(s, t), List.mem_product.2 ⟨List.mem_range.2 hs,
      List.mem_range.2 ht⟩, rfl⟩, ⟨rfl, rfl⟩, hq s t hs ht hst h⟩

/-- **MINIMUM K-CONNECTED SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumKConnectedSubgraph_mem_NP :
    minimumKConnectedSubgraphDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  have he := polyCanonical_list (polyCanonical_prod hn hn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinimumKConnectedSubgraphFeasible i)
    (polyCanonical_prod hn (polyCanonical_prod he (polyCanonical_prod hn hn)))
    (polyDecodable_prod dn (polyDecodable_prod de (polyDecodable_prod dn dn)))
    (polyCanonical_prod he (polyCanonical_list (polyCanonical_prod hn (polyCanonical_prod hn
      (polyCanonical_list (polyCanonical_list hn))))))
    (polyDecodable_prod de (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn
      (polyDecodable_list (polyDecodable_list dn))))))
    (fun x => ?_) polyCheck check_sound (64 * (Polynomial.X + 1) ^ 5) fun i h => ?_
  · cases h : bitDecode (α := MinimumKConnectedSubgraphInstance) x <;>
      simp [minimumKConnectedSubgraphDec, h]
  · simpa using check_complete h.1 h.2

/-! ### Direct tests of the check -/

-- A yes-instance with `K < n` (`0 - 1`, `K = 1, B = 1`).
example : check ((2, [(0, 1)], 1, 1), [(0, 1)], [(0, 1, [[0, 1]]), (1, 0, [[1, 0]])]) = true := by
  decide

-- A yes-instance at the boundary `K = n` (`0 - 1`, `K = 2, B = 1`).
example : check ((2, [(0, 1)], 2, 1), [(0, 1)], []) = true := by decide

-- A yes-instance with `K = 2 < n = 3` (triangle `K_3`, `K = 2, B = 3`).
example : check ((3, [(0, 1), (1, 2), (0, 2)], 2, 3), [(0, 1), (1, 2), (0, 2)],
    [(0, 1, [[0, 1], [0, 2, 1]]), (0, 2, [[0, 2], [0, 1, 2]]), (1, 0, [[1, 0], [1, 2, 0]]),
      (1, 2, [[1, 2], [1, 0, 2]]), (2, 0, [[2, 0], [2, 1, 0]]), (2, 1, [[2, 1], [2, 0, 1]])]) =
    true := by
  decide

-- The 4-cycle is 2-connected: its two pairs of opposite vertices have two disjoint paths each.
example : check ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2, 4), [(0, 1), (1, 2), (2, 3), (0, 3)],
    [(0, 2, [[0, 1, 2], [0, 3, 2]]), (2, 0, [[2, 1, 0], [2, 3, 0]]),
      (1, 3, [[1, 0, 3], [1, 2, 3]]), (3, 1, [[3, 0, 1], [3, 2, 1]])]) = true := by
  decide

-- Repeating the path `0 - 1 - 2` for `(0, 2)` on the same 4-cycle is rejected even though every
-- other part of the certificate is valid.
example : check ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2, 4), [(0, 1), (1, 2), (2, 3), (0, 3)],
    [(0, 2, [[0, 1, 2], [0, 1, 2]]), (2, 0, [[2, 1, 0], [2, 3, 0]]),
      (1, 3, [[1, 0, 3], [1, 2, 3]]), (3, 1, [[3, 0, 1], [3, 2, 1]])]) = false := by
  decide

-- Direct evaluation of `pathsOk` on two disjoint paths, a repeated path, and too few paths.
example :
    let E := [(0, 1), (1, 2), (2, 3), (0, 3)]
    pathsOk 2 E 0 2 [[0, 1, 2], [0, 3, 2]] = true ∧
      pathsOk 2 E 0 2 [[0, 1, 2], [0, 1, 2]] = false ∧ pathsOk 2 E 0 2 [[0, 1, 2]] = false := by
  decide

-- The path `P_3` with `K = 1, B = 2`, accepted; with `K = 2` the same certificate is rejected.
example :
    let c : Certificate := ([(0, 1), (1, 2)], [(0, 1, [[0, 1]]), (0, 2, [[0, 1, 2]]),
      (1, 0, [[1, 0]]), (1, 2, [[1, 2]]), (2, 0, [[2, 1, 0]]), (2, 1, [[2, 1]])])
    check ((3, [(0, 1), (1, 2)], 1, 2), c) = true ∧
      check ((3, [(0, 1), (1, 2)], 2, 2), c) = false := by
  decide

-- Out-of-range edge endpoints (second endpoint, then first endpoint) are rejected
-- even when the remaining edges form a valid 1-connected spanning subgraph with valid paths.
example : check ((2, [(0, 1), (0, 2)], 1, 1), [(0, 1)],
    [(0, 1, [[0, 1]]), (1, 0, [[1, 0]])]) = false := by
  decide

example : check ((2, [(0, 1), (2, 0)], 1, 1), [(0, 1)],
    [(0, 1, [[0, 1]]), (1, 0, [[1, 0]])]) = false := by
  decide

-- An edge list longer than the budget is rejected.
example : check ((3, [(0, 1), (1, 2), (0, 2)], 2, 2), [(0, 1), (1, 2), (0, 2)],
    [(0, 1, [[0, 1], [0, 2, 1]]), (0, 2, [[0, 2], [0, 1, 2]]), (1, 0, [[1, 0], [1, 2, 0]]),
      (1, 2, [[1, 2], [1, 0, 2]]), (2, 0, [[2, 0], [2, 1, 0]]), (2, 1, [[2, 1], [2, 0, 1]])]) =
    false := by
  decide

end MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraph
