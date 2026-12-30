/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# MINIMUM SPANNING TREE DELETING K EDGES belongs to NP

The certificate lists the deleted edges, `n - 1` retained tree edges and cuts witnessing
optimality. Each tree edge must be the only tree edge across one of the cuts and a lightest
remaining edge across it. These cuts certify acyclicity. At each threshold, the heavy tree
edges together with the light edges of *any* competing tree are also acyclic, giving the weight
comparison by counting edges above thresholds. Conversely, in a minimum tree each edge's
fundamental cut works, by a single exchange.

The verifier is a Boolean check on the decoded instance and certificate. It scans only the lists
that they contain, with no loop up to a binary input number. A yes-instance has an accepted
certificate of encoded length at most `4 * (N + 1) ^ 3`, where `N` is the encoded length of the
instance, so `mem_NP_of_polyRaw` gives membership in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdges

open SimpleGraph

/-- A weighted edge `(u, v, w)`: its endpoints `u` and `v`, and its weight `w`. -/
public abbrev Edge := ℕ × ℕ × ℕ
/-- A list of weighted edges. -/
public abbrev Edges := List Edge
/-- The endpoints `(u, v)` of a weighted edge `(u, v, w)`, in the same order. -/
public abbrev ends (e : Edge) := (e.1, e.2.1)

/-- The edge list `E` describes a simple graph on `Fin n`: all endpoints are below `n`, there are
no self-loops, and no edge is listed twice in either orientation, even with different weights. -/
@[expose] public def Simple (n : ℕ) (E : Edges) : Prop :=
  (E.map ends).Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2.1 < n ∧ e.1 ≠ e.2.1 ∧
    (e.2.1, e.1) ∉ E.map ends

private def Cross (S : List ℕ) (e : Edge) : Prop := ¬ (e.1 ∈ S ↔ e.2.1 ∈ S)

private def GoodCut (T R : Edges) (e : Edge) (S : List ℕ) : Prop :=
  Cross S e ∧ (∀ f ∈ T, Cross S f → f = e) ∧ (∀ f ∈ R, Cross S f → e.2.2 ≤ f.2.2)

variable {n : ℕ} {E L T R : Edges} {e : Edge}

/-- If `E` describes a simple graph on `Fin n` (`Simple n E`), then `E` has no repeated entries. -/
public theorem Simple.nodup (h : Simple n E) : E.Nodup := h.1.of_map _

/-- If `E` describes a simple graph on `Fin n` (`Simple n E`), then so does every duplicate-free
list `L` whose entries all belong to `E`. -/
public theorem Simple.restrict (h : Simple n E) (hs : L ⊆ E) (hd : L.Nodup) : Simple n L := by
  refine ⟨hd.map_on fun a ha b hb => (List.nodup_map_iff_inj_on h.nodup).mp h.1
    a (hs ha) b (hs hb), fun a ha => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.2 a (hs ha)
  exact ⟨h₁, h₂, h₃, fun hm => h₄ (List.map_subset _ hs hm)⟩

/-- If every entry of the edge list `L` belongs to the edge list `E`, then the graph of `L` on
`Fin n` is a subgraph of the graph of `E`. -/
public theorem graph_mono (h : L ⊆ E) : edgesGraph n L ≤ edgesGraph n E := by
  intro u v
  simp only [edgesGraph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
  exact fun ⟨hne, ha⟩ => ⟨hne, ha.imp (fun h' => List.map_subset ends h h')
    (fun h' => List.map_subset ends h h')⟩

private theorem graph_perm (h : L.Perm E) : edgesGraph n L = edgesGraph n E :=
  le_antisymm (graph_mono h.subset) (graph_mono h.symm.subset)

private theorem graph_cons (hu : e.1 < n) (hv : e.2.1 < n) (L : Edges) :
    edgesGraph n (e :: L) = edgesGraph n L ⊔ edge ⟨e.1, hu⟩ ⟨e.2.1, hv⟩ := by
  ext u v
  simp only [edgesGraph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, sup_adj, edge_adj,
    Fin.ext_iff, List.map_cons, List.mem_cons, Prod.mk.injEq]
  tauto

/-- If `E` describes a simple graph on `Fin n` (`Simple n E`), then the graph of `E` on `Fin n` has
exactly `E.length` edges. -/
public theorem graph_card (h : Simple n E) : (edgesGraph n E).edgeSet.ncard = E.length := by
  induction E with
  | nil =>
    have h0 : edgesGraph n [] = ⊥ := by
      ext; simp [edgesGraph, Cslib.Complexity.Karp.edgeGraph]
    simp [h0]
  | cons a l ih =>
    obtain ⟨hu, hv, ne, rev⟩ := h.2 a List.mem_cons_self
    have hn : ends a ∉ l.map ends := (List.nodup_cons.mp h.1).1
    have hs := h.restrict (List.tail_subset (a :: l)) (List.nodup_cons.mp h.nodup).2
    let u : Fin n := ⟨a.1, hu⟩
    let v : Fin n := ⟨a.2.1, hv⟩
    have hd : u ≠ v := fun he => ne (congrArg Fin.val he)
    have hm : s(u, v) ∉ (edgesGraph n l).edgeSet := by
      rw [mem_edgeSet, edgesGraph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
      exact fun ha => ha.2.elim hn (fun hr => rev (List.mem_cons_of_mem _ hr))
    rw [graph_cons hu hv, edgeSet_sup, edgeSet_edge]
    have eq : ({s(u, v)} : Set (Sym2 (Fin n))) \ Sym2.diagSet = {s(u, v)} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl
      exact hd
    rw [eq, Set.union_singleton, Set.ncard_insert_of_notMem hm, ih hs, List.length_cons]

/-- If `T` describes a simple graph on `Fin n` (`Simple n T`) and the graph of `T` on `Fin n` is a
tree, then `T.length + 1 = n`. -/
public theorem tree_size (h : Simple n T) (ht : (edgesGraph n T).IsTree) : T.length + 1 = n := by
  simpa only [graph_card h, Nat.card_fin] using ht.ncard_edgeSet_add_one

private theorem tree_of_size (h : Simple n T) (ha : (edgesGraph n T).IsAcyclic)
    (hl : T.length + 1 = n) : (edgesGraph n T).IsTree := by
  rw [isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card, graph_card h, Nat.card_fin]
  exact ⟨ha, hl⟩

private theorem add_crossing {S : List ℕ} (hu : e.1 < n) (hv : e.2.1 < n)
    (he : Cross S e) (hc : ∀ f ∈ L, ¬ Cross S f) (ha : (edgesGraph n L).IsAcyclic) :
    (edgesGraph n (e :: L)).IsAcyclic := by
  have same : ∀ {u v : Fin n}, (edgesGraph n L).Adj u v → (u.val ∈ S ↔ v.val ∈ S) := by
    intro u v h
    rw [edgesGraph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj] at h
    rcases h.2 with h | h
    · obtain ⟨⟨a, b, w⟩, hf, heq⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact not_not.mp (hc _ hf)
    · obtain ⟨⟨a, b, w⟩, hf, heq⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact (not_not.mp (hc _ hf)).symm
  have walk : ∀ {u v : Fin n}, (edgesGraph n L).Walk u v → (u.val ∈ S ↔ v.val ∈ S) := by
    intro u v p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (same h).trans ih
  rw [graph_cons hu hv]
  exact ha.sup_edge_of_not_reachable fun ⟨p⟩ => he (walk p)

/-- A list of edges with private cuts can be added to any forest avoiding all these cuts. -/
private theorem extend_forest (h : Simple n T) (ha : (edgesGraph n L).IsAcyclic)
    (hc : ∀ e ∈ T, ∃ S, Cross S e ∧ (∀ f ∈ T, Cross S f → f = e) ∧
      ∀ f ∈ L, ¬ Cross S f) : (edgesGraph n (T ++ L)).IsAcyclic := by
  induction T with
  | nil => exact ha
  | cons a t ih =>
    obtain ⟨S, he, ht, hl⟩ := hc a List.mem_cons_self
    obtain ⟨hu, hv, -⟩ := h.2 a List.mem_cons_self
    obtain ⟨hnt, hd⟩ := List.nodup_cons.mp h.nodup
    refine add_crossing hu hv he ?_ (ih (h.restrict (List.tail_subset (a :: t)) hd) ?_)
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact fun hx => hnt (ht _ (List.mem_cons_of_mem _ hf) hx ▸ hf)
      · exact hl _ hf
    · intro f hf
      obtain ⟨s, h₁, h₂, h₃⟩ := hc f (List.mem_cons_of_mem _ hf)
      exact ⟨s, h₁, fun b hb => h₂ b (List.mem_cons_of_mem _ hb), h₃⟩

private def heavy (k : ℕ) (e : Edge) := decide (k < e.2.2)

private theorem count_weight (L : Edges) {m : ℕ} (hm : weight L ≤ m) :
    ∑ k ∈ Finset.range m, (L.filter (heavy k)).length = weight L := by
  induction L with
  | nil => simp [weight]
  | cons a l ih =>
    have hw : weight (a :: l) = a.2.2 + weight l := by simp [weight]
    rw [hw] at hm ⊢
    have he : ∀ k, ((a :: l).filter (heavy k)).length =
        (if k < a.2.2 then 1 else 0) + (l.filter (heavy k)).length := by
      intro k; by_cases hk : k < a.2.2 <;> simp [heavy, hk, Nat.add_comm]
    have hr : (Finset.range m).filter (· < a.2.2) = Finset.range a.2.2 := by
      ext; simp only [Finset.mem_filter, Finset.mem_range]; omega
    simp_rw [he]
    rw [Finset.sum_add_distrib, ih (by omega), Finset.sum_boole, hr, Finset.card_range,
      Nat.cast_id]

private theorem optimal (hr : Simple n R) (ht : T ⊆ R) (hd : T.Nodup) (hl : T.length + 1 = n)
    (hc : ∀ e ∈ T, ∃ S, GoodCut T R e S) :
    (edgesGraph n T).IsTree ∧ ∀ U, IsSpanningTree n R U → weight T ≤ weight U := by
  have hs := hr.restrict ht hd
  have forest : (edgesGraph n ([] : Edges)).IsAcyclic := by
    have h0 : edgesGraph n [] = ⊥ := by
      ext; simp [edgesGraph, Cslib.Complexity.Karp.edgeGraph]
    rw [h0]; exact isAcyclic_bot
  have ht' : (edgesGraph n T).IsTree := by
    apply tree_of_size hs _ hl
    rw [← List.append_nil T]
    apply extend_forest hs forest
    intro e he
    obtain ⟨s, h₁, h₂, -⟩ := hc e he
    exact ⟨s, h₁, h₂, by simp⟩
  refine ⟨ht', fun U ⟨hu, tree⟩ => ?_⟩
  have hU := hr.restrict hu.subset (hu.nodup hr.nodup)
  have len := tree_size hU tree
  let m := weight T + weight U
  rw [← count_weight T (m := m) (Nat.le_add_right ..),
    ← count_weight U (m := m) (Nat.le_add_left ..)]
  refine Finset.sum_le_sum fun k _ => ?_
  let H := T.filter (heavy k)
  let B := U.filter fun f => !heavy k f
  have hH : H ⊆ T := List.filter_sublist.subset
  have hB : B ⊆ U := List.filter_sublist.subset
  have ha : (edgesGraph n (H ++ B)).IsAcyclic := by
    apply extend_forest (hs.restrict hH (hd.filter _)) (tree.isAcyclic.anti (graph_mono hB))
    intro e he
    obtain ⟨s, h₁, h₂, h₃⟩ := hc e (hH he)
    refine ⟨s, h₁, fun f hf => h₂ f (hH hf), fun f hf hx => ?_⟩
    have hle := h₃ f (hu.subset (hB hf)) hx
    simp [H, B, heavy] at he hf
    omega
  have hn : (H ++ B).Nodup := by
    refine List.nodup_append.mpr ⟨hd.filter _, hU.nodup.filter _, ?_⟩
    rintro a ha _ hb rfl
    simp [H, B, heavy] at ha hb
    omega
  have hsub : H ++ B ⊆ R := by
    intro f hf
    exact (List.mem_append.mp hf).elim (fun h => ht (hH h)) (fun h => hu.subset (hB h))
  have := tree.connected.nonempty
  have bound := ha.ncard_edgeSet_add_one_le_card
  rw [graph_card (hr.restrict hsub hn), List.length_append, Nat.card_fin] at bound
  have total : (U.filter (heavy k)).length + B.length = U.length := by
    exact (List.length_eq_length_filter_add (l := U) (heavy k)).symm
  change H.length ≤ _
  omega

/-- Recover the input order of a duplicate-free edge selection. -/
private theorem reorder (h : E.Nodup) (hd : L.Nodup) (hs : L ⊆ E) :
    ∃ U : Edges, U.Sublist E ∧ U.Perm L := by
  refine ⟨E.filter (· ∈ L), List.filter_sublist, ?_⟩
  apply (List.perm_ext_iff_of_nodup (h.filter _) hd).mpr
  intro f
  simp only [List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun hm => hs hm

private theorem weight_perm (h : L.Perm E) : weight L = weight E := (h.map _).sum_eq

/-- Removing a tree edge separates its endpoints. The component of the first endpoint
provides a short cut, and a lighter crossing edge would complete a cheaper tree. -/
private theorem fundamental (hr : Simple n R) (ht : IsSpanningTree n R T)
    (hmin : ∀ U, IsSpanningTree n R U → weight T ≤ weight U) (he : e ∈ T) :
    ∃ S : List ℕ, GoodCut T R e S ∧ S.length ≤ n ∧ ∀ v ∈ S, v < n := by
  classical
  have hs := hr.restrict ht.1.subset (ht.1.nodup hr.nodup)
  obtain ⟨hu, hv, hne, rev⟩ := hs.2 e he
  let u : Fin n := ⟨e.1, hu⟩
  let v : Fin n := ⟨e.2.1, hv⟩
  let A := T.erase e
  let G := edgesGraph n A
  have hp : T.Perm (e :: A) := List.perm_cons_erase he
  have hA : A ⊆ T := List.erase_subset
  have hna : ¬ G.Adj u v := by
    unfold G
    rw [edgesGraph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
    rintro ⟨-, ha | ha⟩
    · have hn := (hp.map ends).nodup_iff.mp hs.1
      exact (List.nodup_cons.mp hn).1 ha
    · exact rev (List.map_subset ends hA ha)
  have hforest := ht.2.isAcyclic
  rw [graph_perm hp, graph_cons hu hv, isAcyclic_sup_fromEdgeSet_iff] at hforest
  have hn : ¬ G.Reachable u v := fun h =>
    (hforest.2 h).elim (fun h' => hne (congrArg Fin.val h')) hna
  let S := (List.range n).filter fun i => decide (∃ hi : i < n, G.Reachable u ⟨i, hi⟩)
  have mem (a : Fin n) : a.val ∈ S ↔ G.Reachable u a := by simp [S, a.isLt]
  have hcross : Cross S e := fun h => hn ((mem v).mp (h.mp ((mem u).mpr .rfl)))
  have avoid : ∀ f ∈ A, ¬ Cross S f := by
    intro f hf
    obtain ⟨ha, hb, hab, -⟩ := hs.2 f (hA hf)
    let a : Fin n := ⟨f.1, ha⟩
    let b : Fin n := ⟨f.2.1, hb⟩
    have adj : G.Adj a b := by
      unfold G
      rw [edgesGraph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
      exact ⟨fun h => hab (congrArg Fin.val h), Or.inl (List.mem_map_of_mem (f := ends) hf)⟩
    exact fun hc => hc ((mem a).trans (Iff.trans ⟨fun h => h.trans adj.reachable,
      fun h => h.trans adj.symm.reachable⟩ (mem b).symm))
  refine ⟨S, ⟨hcross, ?_, ?_⟩, (List.length_filter_le ..).trans List.length_range.le,
    fun _ h => List.mem_range.mp (List.mem_filter.mp h).1⟩
  · intro f hf hc
    exact by_contra fun ne => avoid f (hs.nodup.mem_erase_iff.mpr ⟨ne, hf⟩) hc
  · intro f hf hc
    obtain ⟨ha, hb, -⟩ := hr.2 f hf
    have ac := add_crossing ha hb hc avoid hforest.1
    have nd : (f :: A).Nodup := List.nodup_cons.mpr
      ⟨fun h => avoid f h hc, hs.nodup.erase _⟩
    have sub : f :: A ⊆ R := List.cons_subset.mpr ⟨hf, List.Subset.trans hA ht.1.subset⟩
    have len : (f :: A).length + 1 = n := by
      rw [show (f :: A).length = (e :: A).length from rfl, ← hp.length_eq, tree_size hs ht.2]
    obtain ⟨U, hU, hperm⟩ := reorder hr.nodup nd sub
    have h := hmin U ⟨hU, (graph_perm hperm).symm ▸ tree_of_size (hr.restrict sub nd) ac len⟩
    rw [weight_perm hp, weight_perm hperm] at h
    simpa [weight] using h

/-! ### Certificate on decoded data -/

private abbrev Instance := MinimumSpanningTreeDeletingKEdgesInstance
private abbrev Cert := Edges × Edges × List (List ℕ)

private def check (i : Instance) (c : Cert) : Prop :=
  Simple i.1 i.2.1 ∧ 0 < i.2.2.2 ∧ c.1.Nodup ∧ (∀ f ∈ c.1, f ∈ i.2.1) ∧
    c.1.length = i.2.2.1 ∧ c.2.1.Nodup ∧ (∀ f ∈ c.2.1, f ∈ i.2.1 ∧ f ∉ c.1) ∧
    c.2.1.length + 1 = i.1 ∧
    (∀ e ∈ c.2.1, ∃ S ∈ c.2.2, GoodCut c.2.1 (i.2.1.filter (· ∉ c.1)) e S) ∧
    i.2.2.2 ≤ weight c.2.1

private theorem sound {i : Instance} {c : Cert} (h : check i c) :
    WellFormed i ∧ MinimumSpanningTreeDeletingKEdgesFeasible i := by
  obtain ⟨n, E, k, K⟩ := i
  obtain ⟨D, T, C⟩ := c
  obtain ⟨hs, hk, hd, hD, hlen, ht, hT, hl, hc, hK⟩ := h
  let R := E.filter (· ∉ D)
  have hr := hs.restrict (L := R) List.filter_sublist.subset (hs.nodup.filter _)
  have hsub : T ⊆ R := fun f hf => List.mem_filter.mpr
    ⟨(hT f hf).1, decide_eq_true (hT f hf).2⟩
  obtain ⟨tree, hmin⟩ := optimal hr hsub ht hl fun e he => by
    obtain ⟨s, -, hs⟩ := hc e he
    exact ⟨s, hs⟩
  obtain ⟨D', hd', pd⟩ := reorder hs.nodup hd fun {f} => hD f
  obtain ⟨T', ht', pt⟩ := reorder hr.nodup ht hsub
  refine ⟨⟨hs, tree.connected.mono (graph_mono fun {f} hf => (hT f hf).1), hk⟩,
    D', hd', pd.length_eq.trans hlen, T', ?_⟩
  have eq : E.filter (· ∉ D') = R := by
    apply List.filter_congr
    intro f _
    simp only [pd.mem_iff]
  change IsSpanningTree n (E.filter (· ∉ D')) T' ∧ _
  simp only [eq, weight_perm pt]
  exact ⟨⟨ht', by rwa [graph_perm pt]⟩, hmin, hK⟩

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-- If `i` is well-formed and feasible, then some certificate passes `check` and has encoded length
at most `4 * (N + 1) ^ 3`, where `N` is the encoded length of `i`. -/
private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : MinimumSpanningTreeDeletingKEdgesFeasible i) :
    ∃ c, check i c ∧ (bitEncode c).length ≤ 4 * ((bitEncode i).length + 1) ^ 3 := by
  classical
  obtain ⟨n, E, k, K⟩ := i
  obtain ⟨D, hD, hd, T, ht, hmin, hK⟩ := hf
  have hs : Simple n E := hw.1
  let R := E.filter (· ∉ D)
  have hr := hs.restrict (L := R) List.filter_sublist.subset (hs.nodup.filter _)
  have st : IsSpanningTree n R T := ht
  have len := tree_size (hr.restrict st.1.subset (st.1.nodup hr.nodup)) st.2
  choose! cut hcut using fun e he => fundamental hr st hmin he (e := e)
  refine ⟨(D, T, T.map cut), ?_, ?_⟩
  · refine ⟨hs, hw.2.2, hD.nodup hs.nodup, fun _ h => hD.subset h, hd,
      st.1.nodup hr.nodup, fun f h => ?_, len,
      fun e he => ⟨cut e, List.mem_map_of_mem he, (hcut e he).1⟩, hK⟩
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp (st.1.subset h)
    exact ⟨h₁, of_decide_eq_true h₂⟩
  have hT : T.Sublist E := st.1.trans List.filter_sublist
  have hC : (bitEncode (T.map cut)).length ≤ T.length * (2 * (n * (2 * n + 1)) + 1) := by
    rw [← List.length_map cut]
    refine length_bitEncode_list_le fun s h => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact bounded_nat_list_encode_length_le _ n (hcut e he).2.1 (hcut e he).2.2
  have hDE := length_bitEncode_sublist hD
  have hTE := length_bitEncode_sublist hT
  have hE := hT.length_le.trans (length_le_length_bitEncode E)
  simp only [length_bitEncode_prod]
  generalize (bitEncode E).length = b at *
  generalize hN : 2 * (bitEncode n).length + 1 + (2 * b + 1 +
    (2 * (bitEncode k).length + 1 + (bitEncode K).length)) = N
  have hC' : T.length * (2 * (n * (2 * n + 1)) + 1) ≤
      N * (2 * ((N + 1) * (2 * (N + 1) + 1)) + 1) := by
    gcongr <;> omega
  have h₁ : 2 * b + 2 ≤ N := by omega
  nlinarith

/-! ### Polynomial-time checks on raw payloads

`Reads` and `Tests` keep the decoding invariant when composing the frame operations. The
operations run in polynomial time even outside their specified (successfully decoded) inputs.
Verifiers in other modules use them; the membership proof below does not.
-/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

public abbrev Bits := List Bool

section
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

@[expose] public def Reads (f : α → β) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ {x a}, bitDecode x = some a → bitDecode (F x) = some (f a)

@[expose] public def Tests (p : α → Prop) : Prop :=
  ∃ F : Bits → Bool, IsPolyTime F ∧ ∀ {x a}, bitDecode x = some a → (F x = true ↔ p a)

public theorem pack_ok {x y : Bits} {a : α} {b : β} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp [hx, hy]

public theorem Reads.input : Reads (fun a : α => a) :=
  ⟨fun x => x, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun h => h⟩

public theorem Reads.const (b : β) : Reads (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ => bitDecode_bitEncode b⟩

public theorem Reads.fst {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨F, hp, hf⟩ := h
  exact ⟨_, hp.comp polyFirstFrame, fun hx => (decode_pair_fields (hf hx)).1⟩

public theorem Reads.snd {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨F, hp, hf⟩ := h
  exact ⟨_, hp.comp polyAfterFrame, fun hx => (decode_pair_fields (hf hx)).2⟩

public theorem Reads.pre {f : α → β} (h : Reads f) : Reads (fun a : α × γ => f a.1) := by
  obtain ⟨F, hp, hf⟩ := h
  exact ⟨_, polyFirstFrame.comp hp, fun hx => hf (decode_pair_fields hx).1⟩

variable {p q : α → Prop}

public theorem Tests.congr (h : Tests p) (he : ∀ a, p a ↔ q a) : Tests q := by
  rwa [← show p = q from funext fun a => propext (he a)]

public theorem Tests.and (h : Tests p) (k : Tests q) : Tests fun a => p a ∧ q a := by
  obtain ⟨_, hp, hf⟩ := h
  obtain ⟨_, hq, hg⟩ := k
  exact ⟨_, combine Bool.and hp hq, fun hx => by rw [Bool.and_eq_true, hf hx, hg hx]⟩

public theorem Tests.neg (h : Tests p) : Tests fun a => ¬ p a := by
  obtain ⟨_, hp, hf⟩ := h
  exact ⟨_, polyNotB hp, fun hx => by simp [← hf hx]⟩

variable {f g : α → ℕ}

public theorem Reads.eq (h : Reads f) (k : Reads g) : Tests fun a => f a = g a := by
  obtain ⟨_, hp, hf⟩ := h
  obtain ⟨_, hq, hg⟩ := k
  refine ⟨_, polyNatEq hp hq, fun hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (hf hx), Option.some.inj (hg hx)]

public theorem Reads.lt (h : Reads f) (k : Reads g) : Tests fun a => f a < g a := by
  obtain ⟨_, hp, hf⟩ := h
  obtain ⟨_, hq, hg⟩ := k
  refine ⟨_, polyNatLt hp hq, fun hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (hf hx), Option.some.inj (hg hx)]

public theorem Reads.le (h : Reads f) (k : Reads g) : Tests fun a => f a ≤ g a :=
  (k.lt h).neg.congr fun _ => not_lt

variable {l : α → List β} {r : α → β → Prop}

public theorem Reads.count (hl : Reads l) (hf : Reads f) : Tests fun a => (l a).length = f a := by
  obtain ⟨_, hp, h⟩ := hl
  obtain ⟨_, hq, k⟩ := hf
  refine ⟨_, polyFrameCountEq hq hp, fun hx => ?_⟩
  rw [frameCountEq_decode (h hx), decide_eq_true_eq, Option.some.inj (k hx)]

public theorem Reads.all (hl : Reads l) (hr : Tests fun x : α × β => r x.1 x.2) :
    Tests fun a => ∀ b ∈ l a, r a b := by
  classical
  obtain ⟨L, hp, h⟩ := hl
  obtain ⟨F, hq, k⟩ := hr
  let P := fun x y => F (delimit x ++ y)
  have hi : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := P) ((polyPack polyFirstFrame polyAfterFrame).comp hq) hi hp, ?_⟩
  intro x a hx
  rw [allF_decode (Q := fun b => decide (r a b)) (h hx) (fun _ _ hb =>
    Bool.eq_iff_iff.mpr ((k (pack_ok hx hb)).trans decide_eq_true_iff.symm))]
  simp

public theorem Reads.existsMem (hl : Reads l) (hr : Tests fun x : α × β => r x.1 x.2) :
    Tests fun a => ∃ b ∈ l a, r a b := by
  classical
  exact (hl.all (r := fun a b => ¬ r a b) hr.neg).neg.congr fun _ => by simp

/-- **Testing a relation between the entries of a list.** Let `α` and `β` be types with bit string
encodings, let `l` assign to each `a : α` a list of elements of `β`, and let `s` be a relation on
`β`. Suppose that a polynomial-time map sends every bit string that decodes to some `a` to one that
decodes to `l a`, and that a polynomial-time test decides `s b c` on every bit string that decodes
to some `(b, c)`. Then a polynomial-time test decides, on every bit string that decodes to some `a`,
whether `s b c` holds for each entry `b` of `l a` and each later entry `c`. -/
public theorem Reads.pairwise {s : β → β → Prop} (hl : Reads l)
    (hs : Tests fun x : β × β => s x.1 x.2) : Tests fun a => (l a).Pairwise s := by
  have test : Tests fun x : β × List β => ∀ b ∈ x.2, s x.1 b := by
    apply Reads.all (r := fun (x : β × List β) b => s x.1 b) Reads.input.snd
    obtain ⟨_, hp, h⟩ := hs
    exact ⟨_, (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame).comp hp,
      fun hx => h (pack_ok (decode_pair_fields (decode_pair_fields hx).1).1
        (decode_pair_fields hx).2)⟩
  obtain ⟨F, hp, h⟩ := test
  -- At a nonempty list, test its head against its entire tail. On failure leave the state
  -- unchanged, so that it will still be nonempty when the iteration budget expires.
  let step (x : Bits) := if F x then afterFrame x else x
  have hi : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hstep : IsPolyTime step := polyIte hp polyAfterFrame hi
  have hloop := IsPolyTime.iterate hstep 0 fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split <;> have := length_afterFrame_le x <;> omega
  have loop {bs : List Bits} {ys : List β}
      (hw : List.Forall₂ (fun b y => bitDecode b = some y) bs ys) (m : ℕ) (hm : ys.length ≤ m) :
      step^[m] (bs.map delimit).flatten = [] ↔ ys.Pairwise s := by
    induction hw generalizing m with
    | nil =>
      have hnil : step [] = [] := by unfold step; split <;> rfl
      simp [Function.iterate_fixed hnil]
    | @cons b y bs ys hb ht ih =>
      have hd : bitDecode (bs.map delimit).flatten = some ys := by
        change (undelimitBlocks _).bind (List.mapM bitDecode) = _
        rw [undelimitBlocks_flatten_delimit, Option.bind_some]
        exact List.mapM_eq_some_iff_forall₂.mpr ht
      have he := h (pack_ok hb hd)
      rw [List.pairwise_cons, List.map_cons, List.flatten_cons]
      by_cases hf : F (delimit b ++ (bs.map delimit).flatten) = true
      · cases m with
        | zero => simp at hm
        | succ m =>
          have moved : step (delimit b ++ (bs.map delimit).flatten) = (bs.map delimit).flatten := by
            simp [step, hf, afterFrame_delimit]
          rw [Function.iterate_succ_apply, moved]
          exact (ih m (by simpa using hm)).trans (and_iff_right (he.mp hf)).symm
      · have fixed : step (delimit b ++ (bs.map delimit).flatten) =
            delimit b ++ (bs.map delimit).flatten := by simp [step, hf]
        rw [Function.iterate_fixed fixed]
        refine iff_of_false ?_ (fun hh => hf (he.mpr hh.1))
        intro eq
        have := congrArg List.length eq
        simp [length_delimit] at this
  obtain ⟨_, hL, dec⟩ := hl
  refine ⟨_, (hL.comp hloop).comp polyIsEmpty, ?_⟩
  intro x a hx
  have hd := dec hx
  have hn := decoded_list_length_le hd
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hd
  simp only [Function.comp_apply, List.isEmpty_iff, length_bitEncode_bits]
  rw [blocks_decode_sound hb] at hn ⊢
  exact loop (List.mapM_eq_some_iff_forall₂.mp hm) _ (by omega)

public theorem Reads.simple {L : α → Edges} (hl : Reads L) (hn : Reads f) :
    Tests fun x => Simple (f x) (L x) := by
  have h : Reads (fun p : Edge × Edge => p) := Reads.input
  have hd := hl.pairwise (s := fun e g => ends e ≠ ends g)
    (((h.fst.fst.eq h.snd.fst).and (h.fst.snd.fst.eq h.snd.snd.fst)).neg.congr
      fun _ => by simp [ends])
  have he : Reads (fun p : α × Edge => p.2) := Reads.input.snd
  have rev := hl.pre.all (r := fun (p : α × Edge) g => ends g ≠ (p.2.2.1, p.2.1))
    (((Reads.input.snd.fst.eq he.pre.snd.fst).and (Reads.input.snd.snd.fst.eq he.pre.fst)).neg.congr
      fun _ => by simp [ends])
  refine Tests.and (hd.congr fun _ => List.pairwise_map.symm) ?_
  apply Reads.all (r := fun x e => e.1 < f x ∧ e.2.1 < f x ∧ e.1 ≠ e.2.1 ∧
    (e.2.1, e.1) ∉ (L x).map ends) hl
  exact (he.fst.lt hn.pre).and ((he.snd.fst.lt hn.pre).and
    ((he.fst.eq he.snd.fst).neg.and (rev.congr fun _ => by
      simp only [List.mem_map, not_exists, not_and, ne_eq])))

end

/-! ### The check on decoded data -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

open Classical in
/-- The Boolean value of `check` is computed by a raw polynomial-time map. -/
private theorem polyRaw_check : PolyRaw fun p : Instance × Cert => decide (check p.1 p.2) := by
  have hall {α : Type} (l : List α) (p : α → Prop) [DecidablePred p]
      [Decidable (∀ a ∈ l, p a)] : decide (∀ a ∈ l, p a) = l.all fun a => decide (p a) := by
    rw [Bool.eq_iff_iff]; simp
  have hany {α : Type} (l : List α) (p : α → Prop) [DecidablePred p]
      [Decidable (∃ a ∈ l, p a)] : decide (∃ a ∈ l, p a) = l.any fun a => decide (p a) := by
    rw [Bool.eq_iff_iff]; simp
  simp only [check, Simple, GoodCut, Cross, weight, ← List.dedup_eq_self, Bool.decide_and, hall,
    hany, decide_not, decide_implies, dite_eq_ite, ite_not, ← decide_eq_decide]
  fun_prop

/-- **MINIMUM SPANNING TREE DELETING K EDGES belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minimumSpanningTreeDeletingKEdges_mem_NP :
    minimumSpanningTreeDeletingKEdgesDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))
  have de := polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn))
  refine mem_NP_of_polyRaw (α := Instance) (β := Cert)
    (polyCanonical_prod cn (polyCanonical_prod ce (polyCanonical_prod cn cn)))
    (polyDecodable_prod dn (polyDecodable_prod de (polyDecodable_prod dn dn)))
    (polyCanonical_prod ce (polyCanonical_prod ce (polyCanonical_list (polyCanonical_list cn))))
    (polyDecodable_prod de (polyDecodable_prod de (polyDecodable_list (polyDecodable_list dn))))
    (P := fun i => WellFormed i ∧ MinimumSpanningTreeDeletingKEdgesFeasible i) (fun x => ?_)
    polyRaw_check (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 4 * (Polynomial.X + 1) ^ 3) fun i hi => ?_
  · unfold minimumSpanningTreeDeletingKEdgesDec
    cases bitDecode (α := Instance) x <;> simp
  · obtain ⟨c, hc, hl⟩ := complete hi.1 hi.2
    exact ⟨c, decide_eq_true hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdges
