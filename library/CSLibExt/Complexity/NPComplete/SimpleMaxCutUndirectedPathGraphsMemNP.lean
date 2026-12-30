/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphsDefs
import CSLibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitMemNP
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# SIMPLE MAX CUT for undirected path graphs belongs to NP

A certificate for an instance `(n, E, K)` is a triple `(D, R, Ps)`. The check `check` asks that

* the edge list `E` is simple: no entry is repeated, and every entry `(u, v)` has `u < n`, `v < n`
  and `u ≠ v`, and its reversal `(v, u)` is not an entry;
* `0 < K`, and at least `K` edges have exactly one end in the list `D`, so the vertices in `D` are
  one side of a cut that these edges cross;
* `R` lists the depth and the parent of the nodes `0, …, m - 1` of a host tree, where `m` is its
  length: every parent is below `m`, the node `0` has depth `0`, and every other node is deeper
  than its parent. Joining each node `w ≠ 0` to its parent gives a tree (`isTree_of_parent`);
* in each path record `(v, L)` of `Ps`, `L` is a nonempty list of distinct nodes below `m`, each
  joined in the tree to the next, so they are the nodes of a path; the vertices of two records, if
  they differ, are adjacent exactly when their lists share a node; and both ends of every edge have
  a record.

The vertex count `n` is binary, so the check asks for records only at the ends of edges. The other
vertices are isolated, and in `check_sound` each vertex without a record gets a new leaf of the
tree as its path. The definition `DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph` allows
host trees of any size, so the certificate needs a small one: by `exists_small_host`, an undirected
path graph on `k ≥ 1` vertices has a host tree with at most `4 k` nodes. A leaf that ends no path
lies on no path and can be deleted; a node of degree two that ends no path can be contracted into a
neighbour, since every path through it passes through both of its neighbours. When neither
applies, every node other than the at most `2 k` ends of the paths has degree at least three,
and the degree sum `2 (j - 1)` of a tree with `j` nodes gives `j ≤ 4 k - 2`. `check_complete`
applies this to the subgraph induced on the at most `2 |E|` endpoints of edges.

* `check_sound`, `check_complete`: an instance with an accepted certificate is well-formed and
  feasible, and a well-formed feasible instance whose encoding has `N` bits has an accepted
  certificate whose encoding has at most `64 (N + 2)³` bits.
* `polyRaw_check`: the check is raw polynomial-time on decoded values.
* `simpleMaxCutUndirectedPathGraphs_mem_NP`: SIMPLE MAX CUT for undirected path graphs belongs
  to NP, by `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphs

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MaxCut (MaxCutInstance MaxCutFeasible)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod size_le_self)
open UndirectedPathGraphHamiltonianCircuit (exists_small_host isTree_of_parent)

/-! ### The check -/

/-- A certificate `(D, R, Ps)`: vertices `D` on one side of the cut, the depth and the parent of
each node of the host tree `R`, and path records `Ps`, each a vertex with the nodes of its path. -/
private abbrev Certificate := List ℕ × List (ℕ × ℕ) × List (ℕ × List ℕ)

/-- Exactly one end of the edge `e` is in `D`. -/
private def crosses (D : List ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 ∈ D) && !decide (e.2 ∈ D) || !decide (e.1 ∈ D) && decide (e.2 ∈ D)

/-- The depth and the parent of the node `w`: entry `w` of `R`, or `(1, 0)` past its end. -/
private def node (R : List (ℕ × ℕ)) (w : ℕ) : ℕ × ℕ := R.getD w (1, 0)

/-- The nodes `a` and `b` differ, and one of them is not the root `0` and has the other as its
parent in `R`. -/
private def joined (R : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  !decide (a = b) &&
    (!decide (a = 0) && decide ((node R a).2 = b) || !decide (b = 0) && decide ((node R b).2 = a))

/-- Every two consecutive entries of `L` are joined in the tree that `R` describes. -/
private def chain (R : List (ℕ × ℕ)) (L : List ℕ) : Bool :=
  (List.range L.length).all fun i =>
    decide (i + 1 = L.length) || joined R (L.getD i 0) (L.getD (i + 1) 0)

/-- The check of a certificate `(D, R, Ps)` against an instance `(n, es, K)`. -/
private def check (z : MaxCutInstance × Certificate) : Bool :=
  let (n, es, K) := z.1
  let (D, R, Ps) := z.2
  decide (es.dedup = es) &&
    es.all (fun e => decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ es)) &&
    decide (0 < K) && decide (K ≤ (es.filter (crosses D)).length) &&
    decide ((node R 0).1 = 0) &&
    (List.range R.length).all (fun w => decide ((node R w).2 < R.length) &&
      (decide (w = 0) || decide ((node R (node R w).2).1 < (node R w).1))) &&
    Ps.all (fun P => !P.2.isEmpty && decide (P.2.dedup = P.2) &&
      P.2.all (fun a => decide (a < R.length)) && chain R P.2) &&
    Ps.all (fun P => Ps.all fun Q => decide (P.1 = Q.1) ||
      decide ((decide ((P.1, Q.1) ∈ es) || decide ((Q.1, P.1) ∈ es)) =
        P.2.any fun a => decide (a ∈ Q.2))) &&
    es.all fun e => Ps.any (fun P => decide (P.1 = e.1)) && Ps.any fun P => decide (P.1 = e.2)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check chain joined node crosses
  fun_prop

private theorem chain_iff {R : List (ℕ × ℕ)} {L : List ℕ} :
    chain R L = true ↔ L.IsChain fun a b => joined R a b = true := by
  simp only [chain, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.isChain_iff_getElem]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · simpa [hi.ne, hi, Nat.lt_of_succ_lt hi] using h i (Nat.lt_of_succ_lt hi)
  · by_cases hi' : i + 1 < L.length
    · exact Or.inr (by simpa [hi, hi'] using h i hi')
    · exact Or.inl (by omega)

private theorem check_iff {n K : ℕ} {es : List (ℕ × ℕ)} {D : List ℕ} {R : List (ℕ × ℕ)}
    {Ps : List (ℕ × List ℕ)} : check ((n, es, K), D, R, Ps) = true ↔
      MaxCut.WellFormed (n, es, K) ∧ 0 < K ∧ K ≤ (es.filter (crosses D)).length ∧
      ((node R 0).1 = 0 ∧ ∀ w < R.length, (node R w).2 < R.length ∧
        (w = 0 ∨ (node R (node R w).2).1 < (node R w).1)) ∧
      (∀ P ∈ Ps, P.2 ≠ [] ∧ P.2.Nodup ∧ (∀ a ∈ P.2, a < R.length) ∧
        P.2.IsChain fun a b => joined R a b = true) ∧
      (∀ P ∈ Ps, ∀ Q ∈ Ps, P.1 = Q.1 ∨
        ((P.1, Q.1) ∈ es ∨ (Q.1, P.1) ∈ es ↔ ∃ a ∈ P.2, a ∈ Q.2)) ∧
      ∀ e ∈ es, (∃ P ∈ Ps, P.1 = e.1) ∧ ∃ P ∈ Ps, P.1 = e.2 := by
  have hb (a b : Bool) : decide (a = b) = true ↔ (a = true ↔ b = true) := by simp
  simp only [check, chain_iff, MaxCut.WellFormed, hb, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, List.any_eq_true]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self,
    List.isEmpty_eq_false_iff, List.mem_range, and_assoc]

private theorem edgeGraph_adj {n : ℕ} {es : List (ℕ × ℕ)} {u v : Fin n} (h : u ≠ v) :
    (edgeGraph n es).Adj u v ↔ (u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es := by
  simp [edgeGraph, SimpleGraph.fromRel_adj, h]

/-! ### Soundness -/

/-- **Soundness.** An instance `(n, es, K)` with an accepted certificate is well-formed and has a
cut that at least `K` edges cross. -/
private theorem check_sound {i : MaxCutInstance} {c : Certificate} (h : check (i, c) = true) :
    WellFormed i ∧ MaxCutFeasible i := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨D, R, Ps⟩ := c
  obtain ⟨hwf, hK, hcut, ⟨h0, hR⟩, hPs, hcell, hends⟩ := check_iff.1 h
  refine ⟨⟨hwf, ?_, hK⟩, D.toFinset.filter (· < n), by simp, _, List.filter_sublist, hcut,
    fun e he => ?_⟩
  swap
  · -- The two sides of the cut are the vertices in and outside `D`.
    have := hwf.2 e (List.mem_filter.1 he).1
    have := (List.mem_filter.1 he).2
    simp_all [crosses]
  -- The host tree: the records' tree on the nodes below `m`, and a child `m + v` of the root for
  -- each vertex `v`.
  set m := R.length
  have hout : ∀ w, m ≤ w → node R w = (1, 0) := fun w hw => List.getD_eq_default _ _ hw
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [hout 0 h.le] at h0
  have hpar : ∀ w, (node R w).2 < m ∧ (w = 0 ∨ (node R (node R w).2).1 < (node R w).1) := by
    intro w
    rcases lt_or_ge w m with hw | hw
    · exact hR w hw
    · simp [hout w hw, h0, hm]
  let r : Fin (m + n) := ⟨0, by omega⟩
  let par : Fin (m + n) → Fin (m + n) := fun w => ⟨(node R w).2, (hpar w).1.trans_le (by omega)⟩
  let T := SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b
  have hT : T.IsTree := isTree_of_parent r par (fun w => (node R w).1) fun w hw =>
    (hpar w).2.resolve_left fun h => hw (Fin.ext h)
  have hadj : ∀ a b (ha : a < m + n) (hb : b < m + n), joined R a b = true →
      T.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb h
    simpa [joined, T, par, r, SimpleGraph.fromRel_adj] using h
  -- The path of a vertex: that of a record, or its child of the root when it has no record.
  have hpath : ∀ v : Fin n, ∃ L : List ℕ, (L ≠ [] ∧ L.Nodup ∧ (∀ a ∈ L, a < m + n) ∧
      L.IsChain fun a b => joined R a b = true) ∧
      ((v.val, L) ∈ Ps ∨ (∀ P ∈ Ps, P.1 ≠ v) ∧ L = [m + v.val]) := by
    intro v
    by_cases hv : ∃ P ∈ Ps, P.1 = v
    · obtain ⟨⟨_, L⟩, hP, rfl⟩ := hv
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hPs _ hP
      exact ⟨L, ⟨h₁, h₂, fun a ha => (h₃ a ha).trans_le (by omega), h₄⟩, Or.inl hP⟩
    · push Not at hv
      exact ⟨[m + v], by simp, Or.inr ⟨hv, rfl⟩⟩
  choose L hL hrec using hpath
  refine ⟨m + n, T, hT, fun v => ((L v).pmap Fin.mk (hL v).2.2.1).toFinset, fun v => ⟨_, _,
    .ofSupport _ (by simpa using (hL v).1)
      (List.isChain_pmap_of_isChain hadj (hL v).2.2.2 (hL v).2.2.1), ?_, ?_⟩, fun u v huv => ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport]
    exact (hL v).2.1.pmap fun a _ b _ h => Fin.mk.inj h
  · rw [SimpleGraph.Walk.support_ofSupport]
  have hinter : ((((L u).pmap Fin.mk (hL u).2.2.1).toFinset ∩
      ((L v).pmap Fin.mk (hL v).2.2.1).toFinset).Nonempty) ↔ ∃ a ∈ L u, a ∈ L v := by
    simp only [Finset.Nonempty, Finset.mem_inter, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, he⟩
      exact ⟨a, ha, Fin.mk.inj he ▸ hb⟩
    · rintro ⟨a, ha, hb⟩
      exact ⟨_, ⟨a, ha, rfl⟩, a, hb, rfl⟩
  have hno : ∀ a b, (∀ P ∈ Ps, P.1 ≠ a) → ¬ ((a, b) ∈ es ∨ (b, a) ∈ es) := by
    rintro a b ha (h | h)
    · exact (hends _ h).1.elim fun P hP => ha P hP.1 hP.2
    · exact (hends _ h).2.elim fun P hP => ha P hP.1 hP.2
  have huv' : u.val ≠ v := fun h => huv (Fin.ext h)
  rw [edgeGraph_adj huv, hinter]
  rcases hrec u with hu | ⟨hu, hu'⟩ <;> rcases hrec v with hv | ⟨hv, hv'⟩
  · exact (hcell _ hu _ hv).resolve_left huv'
  · have := (hPs _ hu).2.2.1
    exact iff_of_false (fun h => hno _ _ hv h.symm) (by grind)
  · have := (hPs _ hv).2.2.1
    exact iff_of_false (hno _ _ hu) (by grind)
  · exact iff_of_false (hno _ _ hu) (by simp [hu', hv', huv'])

/-! ### Completeness -/

/-- **Completeness.** A well-formed feasible instance has an accepted certificate whose encoding
has at most `64 (N + 2)³` bits, where `N` is the length of the encoding of the instance. -/
private theorem check_complete {i : MaxCutInstance} (hw : WellFormed i) (hf : MaxCutFeasible i) :
    ∃ c : Certificate, check (i, c) = true ∧
      (bitEncode c).length ≤ 64 * ((bitEncode i).length + 2) ^ 3 := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨hwf, hupg, hK⟩ := hw
  obtain ⟨side, -, cut, hcut, hKcut, hcross⟩ := hf
  -- The ends of the edges.
  let W : List ℕ := (es.flatMap fun e => [e.1, e.2]).dedup
  have hW : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W := fun e he => by
    constructor <;> exact List.mem_dedup.2 (List.mem_flatMap.2 ⟨e, he, by simp⟩)
  have hWlt : ∀ v ∈ W, v < n := fun v hv => by
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.1 (List.mem_dedup.1 hv)
    have := hwf.2 e he
    grind
  have hWlen : W.length ≤ 2 * es.length := by
    simpa [List.length_flatMap, mul_comm] using
      (List.dedup_sublist (es.flatMap fun e => [e.1, e.2])).length_le
  have hk : 0 < W.length := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil cut
      (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le hK hKcut))
    exact List.length_pos_of_mem (hW e (hcut.subset he)).1
  let emb : Fin W.length → Fin n := fun j => ⟨W[j], hWlt _ (List.getElem_mem _)⟩
  have hemb : Function.Injective emb := fun i j h =>
    Fin.ext ((List.nodup_dedup _).getElem_inj_iff.1 (congrArg Fin.val h))
  -- The subgraph induced on them is an undirected path graph with a small host tree.
  obtain ⟨m, hm4, T, hT, P, hp, hG⟩ := exists_small_host (G := (edgeGraph n es).comap emb) hk <| by
    obtain ⟨m₀, T, hT, P, hp, hG⟩ := hupg
    exact ⟨m₀, T, hT, fun j => P (emb j), fun j => hp (emb j), fun i j hij => hG _ _ (hemb.ne hij)⟩
  choose a b p hpath hsupp using hp
  have : Nonempty (Fin m) := hT.connected.nonempty
  let r : Fin m := ⟨0, Fin.pos_iff_nonempty.2 this⟩
  choose! par hpar using fun w (hw : w ≠ r) => SimpleGraph.exists_parent hT.connected hw
  -- The parents describe the whole tree.
  have hTle : T ≤ SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b := by
    refine (SimpleGraph.isTree_iff_minimal_connected.1 hT).2
      (isTree_of_parent r par (T.dist r) fun w hw => by have := (hpar w hw).2; omega).connected ?_
    intro u v huv
    rcases huv.2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    exacts [(hpar u hu).1, (hpar v hv).1.symm]
  let D : List ℕ := W.filter (· ∈ side)
  let R : List (ℕ × ℕ) := List.ofFn fun w : Fin m => (T.dist r w, (par w).val)
  let L : Fin W.length → List ℕ := fun j => (p j).support.map Fin.val
  let Ps : List (ℕ × List ℕ) := List.ofFn fun j : Fin W.length => (W[j], L j)
  have hRlen : R.length = m := by simp [R]
  have hnode : ∀ w (hw : w < m), node R w = (T.dist r ⟨w, hw⟩, (par ⟨w, hw⟩).val) := fun w hw => by
    simp [node, R, hw]
  have hrec : ∀ v ∈ W, ∃ P ∈ Ps, P.1 = v := fun v hv => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact ⟨_, List.mem_ofFn.2 ⟨⟨j, hj⟩, rfl⟩, rfl⟩
  have hD : cut.filter (crosses D) = cut := List.filter_eq_self.2 fun e he => by
    simpa [crosses, D, hW e (hcut.subset he)] using hcross e he
  refine ⟨(D, R, Ps), check_iff.2 ⟨hwf, hK, hKcut.trans ?_, ⟨?_, ?_⟩, ?_, ?_, fun e he =>
    ⟨hrec _ (hW e he).1, hrec _ (hW e he).2⟩⟩, ?_⟩
  · rw [← hD]
    exact (hcut.filter _).length_le
  · simp [hnode 0 r.2, r]
  · intro w hw
    rw [hRlen] at hw ⊢
    simp only [hnode w hw, hnode _ (par _).2, Fin.is_lt, true_and]
    refine or_iff_not_imp_left.2 fun h => ?_
    have := (hpar ⟨w, hw⟩ fun h' => h (congrArg Fin.val h')).2
    simp only [Fin.eta]
    omega
  · intro P hP
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hP
    refine ⟨by simp [L], (hpath j).support_nodup.map Fin.val_injective, by simp [L, hRlen], ?_⟩
    refine (List.isChain_map _).2 ((p j).isChain_adj_support.imp fun u v huv => ?_)
    simpa [joined, hnode, SimpleGraph.fromRel_adj, r, Fin.ext_iff] using hTle huv
  · intro P hP Q hQ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hP
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hQ
    refine or_iff_not_imp_left.2 fun hij => ?_
    have hij' : i ≠ j := fun h => hij (by rw [h])
    rw [← edgeGraph_adj (u := emb i) (v := emb j) (hemb.ne hij')]
    refine (hG i j hij').trans ?_
    simp [Finset.Nonempty, ← hsupp, L, Fin.val_inj]
  · -- The size of the certificate.
    set N := (bitEncode (n, es, K)).length with hN
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hN ⊢
    have hes := PolyRaw.length_le_encode_list es
    have hWN : W.length ≤ N := by omega
    have hmN : m ≤ 4 * N := by omega
    have hsize : ∀ v ∈ W, v.size ≤ N := fun v hv => by
      have := Nat.size_le_size (hWlt v hv).le
      omega
    have h₁ := PolyRaw.length_encode_list_le D N fun v hv => by
      simpa using hsize v (List.mem_filter.1 hv).1
    have h₂ := PolyRaw.length_encode_list_le R (12 * N + 1) fun ρ hρ => by
      obtain ⟨w, rfl⟩ := List.mem_ofFn.1 hρ
      obtain ⟨q, hq, hlen⟩ := hT.connected.exists_path_of_dist r w
      have := hq.length_lt.trans_eq (Fintype.card_fin m)
      have := size_le_self (T.dist r w)
      have := size_le_self (par w)
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    have h₃ := PolyRaw.length_encode_list_le Ps (2 * N + 1 + 4 * N * (2 * (4 * N) + 1))
      fun P hP => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hP
        have hl := PolyRaw.length_encode_list_le (L j) (4 * N) fun a ha => by
          obtain ⟨w, -, rfl⟩ := List.mem_map.1 ha
          have := size_le_self w
          rw [BinaryNatEncoding.length_bitEncode]
          omega
        have hLj : (L j).length ≤ 4 * N := by
          have := (hpath j).support_nodup.length_le_card
          rw [Fintype.card_fin] at this
          simpa [L] using this.trans hmN
        have := hsize W[j] (List.getElem_mem _)
        have := Nat.mul_le_mul_right (2 * (4 * N) + 1) hLj
        simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
        omega
    have hDN : D.length ≤ N := (List.length_filter_le _ W).trans hWN
    have hPN : Ps.length ≤ N := by simpa [Ps] using hWN
    linarith [h₁.trans (Nat.mul_le_mul_right _ hDN),
      h₂.trans (Nat.mul_le_mul_right _ (hRlen.trans_le hmN)),
      h₃.trans (Nat.mul_le_mul_right _ hPN)]

/-! ### Membership in NP -/

/-- **SIMPLE MAX CUT for undirected path graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutUndirectedPathGraphs_mem_NP :
    simpleMaxCutUndirectedPathGraphsDec ∈ Cslib.Complexity.NP := by
  have cn : PolyCanonical ℕ := polyCanonical_nat
  have dn : PolyDecodable ℕ := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  have cp := polyCanonical_list (polyCanonical_prod cn (polyCanonical_list cn))
  have dp := polyDecodable_list (polyDecodable_prod dn (polyDecodable_list dn))
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod ce cn))
    (polyDecodable_prod dn (polyDecodable_prod de dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod ce cp))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod de dp))
    (P := fun i => WellFormed i ∧ MaxCutFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => check_sound) (64 * (Polynomial.X + 2) ^ 3) fun i hi => ?_
  · unfold simpleMaxCutUndirectedPathGraphsDec
    cases bitDecode (α := MaxCutInstance) x <;> simp
  · simpa using check_complete hi.1 hi.2

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphs
