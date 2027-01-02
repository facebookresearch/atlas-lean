/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KSpanningTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# K-SPANNING TREE belongs to NP

The verifier checks well-formedness directly: a simple graph on `n` vertices, `0 < k ≤ n` and
`0 < K`. It reads a list of records `(v, d, j)`: a vertex, a depth and an index into the edge
list. The first vertex is the root; its index is ignored. There must be at least `k` records,
with all vertices distinct and below `n`. For each non-root record, the indexed edge must join
its vertex to a listed vertex of smaller depth. The sum of the parent edge weights must be at
most `K`.

A passing list gives a tree: following parent edges reaches the root, and there is one edge
fewer than vertices. Conversely, for a well-formed instance with a subtree of at least `k`
vertices and weight at most `K`, `check_complete` uses distances to a root in that subtree as
depths. The list it constructs has at most one more record than the input has edges, and its
encoding uses at most `3 X²` bits for canonical instance encoding length `X`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KSpanningTree

open BoundedDiameterSpanningTree (BoundedDiameterSpanningTreeInstance endpoints Graph weight)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)

/-! ### The check on decoded instances -/

/-- An entry `(u, v, w)` of the edge list: the edge `{u, v}` with weight `w`. -/
private abbrev Edge := ℕ × ℕ × ℕ

/-- A vertex, its depth and the index of its parent edge (ignored at the root). -/
private abbrev Rec := ℕ × ℕ × ℕ

/-- The entry at index `j`, and `(0, 0, 0)` past the end. -/
private def edgeAt (E : List Edge) (j : ℕ) : Edge := E.getD j (0, 0, 0)

/-- The entry `e` joins `a` and `b`. -/
private def joins (e : Edge) (a b : ℕ) : Bool :=
  decide (e.1 = a) && decide (e.2.1 = b) || decide (e.1 = b) && decide (e.2.1 = a)

/-- The check of a certificate against a decoded instance. -/
private def check (i : BoundedDiameterSpanningTreeInstance) (R : List Rec) : Bool :=
  letI : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  decide (WellFormed i) && decide (i.2.2.1 ≤ R.length) && decide (R.map Prod.fst).Nodup &&
    R.all (fun q => decide (q.1 < i.1)) &&
    R.tail.all (fun q => decide (q.2.2 < i.2.1.length) &&
      R.any fun u => decide (u.2.1 < q.2.1) && joins (edgeAt i.2.1 q.2.2) u.1 q.1) &&
    decide ((R.tail.map fun q => (edgeAt i.2.1 q.2.2).2.2).sum ≤ i.2.2.2)

/-! ### Soundness -/

private theorem joins_iff {e : Edge} {a b : ℕ} :
    joins e a b = true ↔ s(e.1, e.2.1) = s(a, b) := by
  simp [joins]

/-- The parent edge of a record, as an unordered pair of numbers. -/
private def parentEdge (E : List Edge) (q : Rec) : Sym2 ℕ :=
  s((edgeAt E q.2.2).1, (edgeAt E q.2.2).2.1)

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

/-- **Soundness.** A passing certificate gives a well-formed instance with a subtree of at least `k`
vertices and weight at most `K`: the vertices of the records, joined by their parent edges. -/
private theorem check_sound {i : BoundedDiameterSpanningTreeInstance} {R : List Rec}
    (h : check i R = true) : WellFormed i ∧ KSpanningTreeFeasible i := by
  obtain ⟨n, E, k, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hwf, hkR⟩, hnodupV⟩, hrec⟩, hparent⟩, hsum⟩ := h
  refine ⟨hwf, ?_⟩
  have hE' : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n ∧ e.1 ≠ e.2.1 := by
    intro e he
    have he' := hwf.1.2 (e.1, e.2.1) (List.mem_map.mpr ⟨e, he, rfl⟩)
    exact ⟨he'.1, he'.2.1, he'.2.2.1⟩
  have hR := List.ne_nil_of_length_pos (hwf.2.1.trans_le hkR)
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hR
  have huniq : ∀ u ∈ a :: l, ∀ q ∈ a :: l, u.1 = q.1 → u = q :=
    fun u hu q hq h => List.inj_on_of_nodup_map hnodupV hu hq h
  have hlnd : l.Nodup := (List.Nodup.of_map _ hnodupV).of_cons
  have hpar : ∀ q ∈ l, edgeAt E q.2.2 ∈ E ∧
      ∃ u ∈ a :: l, u.2.1 < q.2.1 ∧ parentEdge E q = s(u.1, q.1) := by
    intro q hq
    obtain ⟨hj, u, hu, hdu, hjoin⟩ := hparent q hq
    refine ⟨?_, u, hu, hdu, joins_iff.mp hjoin⟩
    rw [edgeAt, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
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
        exact ⟨⟨q.1, hrec q hq⟩, hm, rfl⟩
    rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodupV, List.length_map]
  have hedges : Nat.card T'.coe.edgeSet = l.length := by
    rw [Nat.card_coe_set_eq,
      ← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      SimpleGraph.Subgraph.image_coe_edgeSet_coe,
      ← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective), himage,
      Set.ncard_coe_finset, List.toFinset_card_of_nodup hPSnd, List.length_map]
  -- Every vertex reaches the root along parent edges.
  have ha : a.1 < n := hrec a List.mem_cons_self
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
        let y : T'.verts := ⟨⟨u.1, hrec u hu⟩, List.mem_map.mpr ⟨u, hu, rfl⟩⟩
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
    have hq : ∀ q ∈ l, (pairWeight E ∘ parentEdge E) q = (edgeAt E q.2.2).2.2 :=
      fun q hq => pairWeight_eq hwf (hpar q hq).1
    rw [List.map_congr_left hq]
    exact hsum
  refine ⟨T', htree, ?_, hweight⟩
  change k ≤ T'.verts.ncard
  rw [← Nat.card_coe_set_eq, hverts]
  exact hkR

/-! ### Completeness -/

/-- For a well-formed instance with a subtree of at least `k` vertices and weight at most `K`,
there is a passing list of at most `m + 1` records, where `m` is the number of input edges.
Each record in this list has vertex below `n` and depth and index at most `m`. -/
private theorem check_complete {n k K : ℕ} {E : List Edge} (hwf : WellFormed (n, E, k, K))
    (hf : KSpanningTreeFeasible (n, E, k, K)) :
    ∃ R : List Rec, check (n, E, k, K) R = true ∧ R.length ≤ E.length + 1 ∧
      ∀ q ∈ R, q.1 < n ∧ q.2.1 ≤ E.length ∧ q.2.2 ≤ E.length := by
  classical
  obtain ⟨T, htree, hkT, hwt⟩ := hf
  -- List the vertices of `T`, taking the first as root.
  have hVSnd := T.verts.toFinset.nodup_toList
  have hmemVS : ∀ x, x ∈ T.verts.toFinset.toList ↔ x ∈ T.verts := fun x => by simp
  have hlenVS : T.verts.toFinset.toList.length = T.verts.ncard := by
    rw [Finset.length_toList, Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hne : T.verts.toFinset.toList ≠ [] := by
    obtain ⟨x⟩ := htree.connected.nonempty
    intro h
    have := (hmemVS x.1).mpr x.2
    rw [h] at this
    exact List.not_mem_nil this
  obtain ⟨r, rest, hVSeq⟩ := List.exists_cons_of_ne_nil hne
  rw [hVSeq] at hVSnd hmemVS hlenVS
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
      rw [Sym2.map_mk, ← hex, pairWeight_eq hwf hmem]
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
  -- Supply a dummy index for the root, which has no parent.
  let record : Fin n → Rec := fun x => (x.val, d x, if x = r then 0 else jx x)
  refine ⟨(r :: rest).map record, ?_, by simpa using hrestlen, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
      ← List.map_tail, List.tail_cons]
    refine ⟨⟨⟨⟨⟨hwf, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [List.length_map, hlenVS]
      exact hkT
    · rw [List.map_map]
      exact hVSnd.map Fin.val_injective
    · intro q hq
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hq
      exact x.isLt
    · intro q hq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      obtain ⟨hxT, hxr⟩ := hrest x hx
      obtain ⟨hpT, hj, hdp, hpe, -⟩ := hparspec x hxT hxr
      simp only [record, hxr, ↓reduceIte]
      exact ⟨hj, record (par x), List.mem_map.mpr ⟨_, (hmemVS _).mpr hpT, rfl⟩,
        hdp, joins_iff.mpr hpe⟩
    · rw [List.map_map]
      refine le_of_eq_of_le (congrArg List.sum (List.map_congr_left ?_)) hwsum
      intro x hx
      simp [record, (hrest x hx).2, w]
  · intro q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    have hxT := (hmemVS x).mp hx
    refine ⟨x.isLt, ?_, ?_⟩
    · have := hdlt x hxT
      rw [← hlenVS, List.length_cons] at this
      change d x ≤ E.length
      omega
    · dsimp only [record]
      split_ifs with hxr
      · exact Nat.zero_le _
      · exact (hparspec x hxT hxr).2.1.le

/-! ### The typed verifier -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem checkPoly :
    PolyRaw (fun z : BoundedDiameterSpanningTreeInstance × List Rec => check z.1 z.2) := by
  simp only [check, WellFormed, endpoints, edgeAt, joins, ← List.drop_one, ← List.dedup_eq_self,
    Bool.decide_and, List.decide_forall_mem, ne_eq, decide_not]
  fun_prop

/-- For `m` input edges and canonical instance encoding length `X`, any list of at most `m + 1`
records with vertices below `n` and depths and indices at most `m` uses at most `3 X²` bits. -/
private theorem length_certificate_le {n k K : ℕ} {E : List Edge} {R : List Rec}
    (hR : R.length ≤ E.length + 1)
    (hRb : ∀ q ∈ R, q.1 < n ∧ q.2.1 ≤ E.length ∧ q.2.2 ≤ E.length) :
    (bitEncode R).length ≤ 3 * (bitEncode (n, E, k, K)).length ^ 2 := by
  have hrec : ∀ q ∈ R, (bitEncode q).length ≤ 2 * n.size + 3 * E.length + 2 := by
    intro q hq
    obtain ⟨hv, hd, hj⟩ := hRb q hq
    have := Nat.size_le_size hv.le
    have := (size_le_self _).trans hd
    have := (size_le_self _).trans hj
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  refine (length_bitEncode_list_le hrec).trans ?_
  rw [sq, ← mul_assoc, mul_comm (3 * _)]
  have := PolyRaw.length_le_encode_list E
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- **K-SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem kSpanningTree_mem_NP :
    kSpanningTreeDec ∈ Cslib.Complexity.NP := by
  classical
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have cl := polyCanonical_list (polyCanonical_prod polyCanonical_nat cp)
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have dl := polyDecodable_list (polyDecodable_prod polyDecodable_nat dp)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ KSpanningTreeFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod cl cp))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dl dp)) cl dl
    (fun x => ?_) checkPoly (fun _ _ h => check_sound h)
    (Polynomial.C 3 * Polynomial.X ^ 2) (fun i hg => ?_)
  · cases hx : bitDecode (α := BoundedDiameterSpanningTreeInstance) x <;>
      simp [kSpanningTreeDec, hx]
  · obtain ⟨n, E, k, K⟩ := i
    obtain ⟨R, h, hR, hRb⟩ := check_complete hg.1 hg.2
    exact ⟨R, h, by simpa using length_certificate_le (k := k) (K := K) hR hRb⟩

end MetaMathlibExt.Complexity.NPComplete.KSpanningTree
