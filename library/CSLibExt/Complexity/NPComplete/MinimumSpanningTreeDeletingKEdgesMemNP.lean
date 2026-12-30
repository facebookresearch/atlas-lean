/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesDefs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# MINIMUM SPANNING TREE DELETING K EDGES belongs to NP

The certificate lists the deleted edges, `n - 1` retained tree edges, cuts witnessing
optimality and a trace of the weight sum. Each tree edge must be the only tree edge across
one of the cuts and a lightest remaining edge across it. These cuts certify acyclicity.
At each threshold, the heavy tree edges together with the light edges of *any* competing
tree are also acyclic, giving the weight comparison by counting edges above thresholds.
Conversely, in a minimum tree each edge's fundamental cut works, by a single exchange.

The verifier scans only supplied lists. Its polynomial-time bounds use the raw frames, not
a canonical-encoding assumption or a loop up to a binary input number.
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
private abbrev Sums := List (ℕ × ℕ)
private abbrev Cert := Edges × Edges × List (List ℕ) × ℕ × Sums

/-- Each pair records the weight of a suffix before and after dropping its head. -/
private def Trace (T : Edges) (z : ℕ) (W : Sums) : Prop :=
  List.Forall₂ (fun e p => e.2.2 + p.2 = p.1) T W ∧
    List.Forall₂ (fun p q => p.2 = q.1) ((0, z) :: W) (W ++ [(0, 0)])

private theorem Trace.total {z : ℕ} {W : Sums} (h : Trace T z W) : weight T = z := by
  have aux (p : ℕ × ℕ) (h₁ : List.Forall₂ (fun (e : Edge) (q : ℕ × ℕ) => e.2.2 + q.2 = q.1) T W)
      (h₂ : List.Forall₂ (fun p q => p.2 = q.1) (p :: W) (W ++ [(0, 0)])) : weight T = p.2 := by
    clear h
    induction h₁ generalizing p with
    | nil => exact (List.forall₂_cons.mp h₂).1.symm
    | cons hq _ ih =>
      obtain ⟨he, hl⟩ := List.forall₂_cons.mp h₂
      rw [he, ← hq, ← ih _ hl]
      simp [weight]
  exact aux (0, z) h.1 h.2

private def sums : Edges → Sums
  | [] => []
  | e :: l => (weight (e :: l), weight l) :: sums l

private theorem trace_sums (T : Edges) : Trace T (weight T) (sums T) := by
  have aux (p : ℕ × ℕ) (h : p.2 = weight T) :
      List.Forall₂ (fun q r => q.2 = r.1) (p :: sums T) (sums T ++ [(0, 0)]) := by
    induction T generalizing p with
    | nil => exact .cons h .nil
    | cons e t ih => exact .cons h (ih _ rfl)
  refine ⟨?_, aux _ rfl⟩
  clear aux
  induction T with
  | nil => exact .nil
  | cons e t ih => exact .cons (by simp [weight]) ih

private def check (i : Instance) (c : Cert) : Prop :=
  Simple i.1 i.2.1 ∧ 0 < i.2.2.2 ∧ c.1.Nodup ∧ (∀ f ∈ c.1, f ∈ i.2.1) ∧
    c.1.length = i.2.2.1 ∧ c.2.1.Nodup ∧ (∀ f ∈ c.2.1, f ∈ i.2.1 ∧ f ∉ c.1) ∧
    c.2.1.length + 1 = i.1 ∧
    (∀ e ∈ c.2.1, ∃ S ∈ c.2.2.1, GoodCut c.2.1 (i.2.1.filter (· ∉ c.1)) e S) ∧
    i.2.2.2 ≤ c.2.2.2.1 ∧ Trace c.2.1 c.2.2.2.1 c.2.2.2.2

private theorem sound {i : Instance} {c : Cert} (h : check i c) :
    WellFormed i ∧ MinimumSpanningTreeDeletingKEdgesFeasible i := by
  obtain ⟨n, E, k, K⟩ := i
  obtain ⟨D, T, C, z, W⟩ := c
  obtain ⟨hs, hk, hd, hD, hlen, ht, hT, hl, hc, hK, hz⟩ := h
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
  exact ⟨⟨ht', by rwa [graph_perm pt]⟩, hmin, hz.total.symm ▸ hK⟩

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MaximumWeightConnectedSubgraph (length_encode_list_le size_decodeNat_le polyNatAdd)

private theorem sum_bound (T : Edges) {m : ℕ} (ht : T.length ≤ m)
    (hw : ∀ e ∈ T, e.2.2.size ≤ m) : (weight T).size ≤ m + m := by
  rw [Nat.size_le, pow_add]
  have h := (T.map (·.2.2)).sum_le_length_nsmul (2 ^ m) (by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact (Nat.size_le.mp (hw e he)).le)
  rw [List.length_map, smul_eq_mul] at h
  exact lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right (ht.trans_lt Nat.lt_two_pow_self) (by simp))

private theorem sums_bound (T : Edges) {m : ℕ} (hw : (weight T).size ≤ m) :
    (bitEncode (sums T)).length ≤ T.length * (2 * (3 * m + 1) + 1) := by
  have aux : (sums T).length = T.length ∧ ∀ p ∈ sums T, p.1.size ≤ m ∧ p.2.size ≤ m := by
    induction T with
    | nil => simp [sums]
    | cons e t ih =>
      have ht : (weight t).size ≤ m := (Nat.size_le_size
        (show weight t ≤ weight (e :: t) by simp [weight])).trans hw
      simp only [sums, List.length_cons, (ih ht).1, List.forall_mem_cons]
      exact ⟨trivial, ⟨hw, ht⟩, (ih ht).2⟩
  rw [← aux.1]
  refine length_encode_list_le _ _ fun p hp => ?_
  obtain ⟨h₁, h₂⟩ := aux.2 p hp
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
    BinaryNatEncoding.length_bitEncode]
  omega

private theorem complete {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : MinimumSpanningTreeDeletingKEdgesFeasible i) :
    ∃ c, check i c ∧ (bitEncode c).length ≤ 100 * (x.length + 1) ^ 3 := by
  classical
  obtain ⟨n, E, k, K⟩ := i
  obtain ⟨D, hD, hd, T, ht, hmin, hK⟩ := hf
  have hs : Simple n E := hw.1
  let R := E.filter (· ∉ D)
  have hr := hs.restrict (L := R) List.filter_sublist.subset (hs.nodup.filter _)
  have st : IsSpanningTree n R T := ht
  have len := tree_size (hr.restrict st.1.subset (st.1.nodup hr.nodup)) st.2
  choose! cut hcut using fun e he => fundamental hr st hmin he (e := e)
  let C := T.map cut
  refine ⟨(D, T, C, weight T, sums T), ?_, ?_⟩
  · refine ⟨hs, hw.2.2, hD.nodup hs.nodup, fun _ h => hD.subset h, hd,
      st.1.nodup hr.nodup, ?_, len, ?_, hK, trace_sums T⟩
    · intro f h
      obtain ⟨h₁, h₂⟩ := List.mem_filter.mp (st.1.subset h)
      exact ⟨h₁, of_decide_eq_true h₂⟩
    · exact fun e he => ⟨cut e, List.mem_map_of_mem he, (hcut e he).1⟩
  let m := x.length + 1
  have hE : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hT : T.Sublist E := st.1.trans List.filter_sublist
  have htl : T.length ≤ m := hT.length_le.trans (hE.trans (Nat.le_succ _))
  have hn : n ≤ m := by have := hT.length_le; unfold m; omega
  have hsize : ∀ e ∈ E, e.2.2.size ≤ m := by
    obtain ⟨p, r, heq, -, h⟩ := decoded_pair_parts hx
    obtain ⟨q, t, hrq, hq, -⟩ := decoded_pair_parts h
    have he := sum_le_of_decode (fun e : Edge => e.2.2.size) (fun b e hb => by
      obtain ⟨a, s, rfl, -, hs'⟩ := decoded_pair_parts hb
      have hz := size_decodeNat_le (afterFrame s)
      rw [Option.some.inj (decode_pair_fields hs').2] at hz
      refine hz.trans ?_
      rw [List.length_append, length_delimit]
      have := length_afterFrame_le s
      omega) hq
    intro e he'
    have hle := (List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : Edge => a.2.2.size)
      he')).trans he
    unfold m
    rw [heq, hrq, List.length_append, List.length_append, length_delimit, length_delimit]
    omega
  have edgeBound (L : Edges) (h : L.Sublist E) :
      (bitEncode L).length ≤ m * (2 * (5 * m + 2) + 1) := by
    refine (length_encode_list_le _ L ?_).trans (Nat.mul_le_mul_right _
      (h.length_le.trans (hE.trans (Nat.le_succ _))))
    intro e he
    obtain ⟨ha, hb, -⟩ := hs.2 e (h.subset he)
    have hu := Nat.size_le.mpr ((ha.trans_le hn).trans Nat.lt_two_pow_self)
    have hv := Nat.size_le.mpr ((hb.trans_le hn).trans Nat.lt_two_pow_self)
    have hz := hsize e (h.subset he)
    change (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++ bitEncode e.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have cutBound : (bitEncode C).length ≤ T.length * (2 * (n * (2 * n + 1)) + 1) := by
    rw [← show C.length = T.length from List.length_map cut]
    refine length_encode_list_le _ _ fun s h => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact bounded_nat_list_encode_length_le _ n (hcut e he).2.1 (hcut e he).2.2
  have hz := sum_bound T htl fun e he => hsize e (hT.subset he)
  have sw := sums_bound T hz
  change (delimit (bitEncode D) ++ (delimit (bitEncode T) ++ (delimit (bitEncode C) ++
    (delimit (bitEncode (weight T)) ++ bitEncode (sums T))))).length ≤ 100 * m ^ 3
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hc := cutBound.trans (show T.length * (2 * (n * (2 * n + 1)) + 1) ≤
      m * (2 * (m * (2 * m + 1)) + 1) by gcongr)
  have hw' := sw.trans (Nat.mul_le_mul_right _ htl)
  have hm : 1 ≤ m := Nat.succ_pos _
  have hm₂ : m ≤ m ^ 2 := by nlinarith
  have hm₃ : m ^ 2 ≤ m ^ 3 := by nlinarith
  linarith [edgeBound D hD, edgeBound T hT]

/-! ### Polynomial-time checks on raw payloads

`Reads` and `Tests` keep the decoding invariant when composing the frame operations. The
operations run in polynomial time even outside their specified (successfully decoded) inputs.
-/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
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

private theorem Reads.pair {f : α → β} {g : α → γ} (h : Reads f) (k : Reads g) :
    Reads (fun a => (f a, g a)) := by
  obtain ⟨F, hp, hf⟩ := h
  obtain ⟨G, hq, hg⟩ := k
  exact ⟨_, polyPack hp hq, fun hx => pack_ok (hf hx) (hg hx)⟩

private theorem Reads.cons {f : α → β} {g : α → List β} (h : Reads f) (k : Reads g) :
    Reads (fun a => f a :: g a) := by
  obtain ⟨F, hp, hf⟩ := h
  obtain ⟨G, hq, hg⟩ := k
  refine ⟨_, polyPack hp hq, fun hx => ?_⟩
  rw [decode_list_delimit, hf hx, Option.bind_some, hg hx, Option.map_some]

private theorem Reads.snoc {f : α → List β} (h : Reads f) (b : β) :
    Reads (fun a => f a ++ [b]) := by
  obtain ⟨F, hp, hf⟩ := h
  refine ⟨_, StreamScan.polyAppend hp (polyConst (delimit (bitEncode b))), ?_⟩
  intro x a hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp (hf hx)
  have he : F x ++ delimit (bitEncode b) = ((bs ++ [bitEncode b]).map delimit).flatten := by
    rw [blocks_decode_sound hb]; simp
  change (undelimitBlocks (F x ++ delimit (bitEncode b))).bind (List.mapM bitDecode) = _
  rw [he, undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr (List.rel_append (List.mapM_eq_some_iff_forall₂.mp hm)
    (.cons (bitDecode_bitEncode b) .nil))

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

private theorem Tests.imp (h : Tests p) (k : Tests q) : Tests fun a => p a → q a :=
  (h.and k.neg).neg.congr fun _ => by tauto

private theorem Tests.iff (h : Tests p) (k : Tests q) : Tests fun a => p a ↔ q a :=
  ((h.imp k).and (k.imp h)).congr fun _ => iff_def.symm

variable {f g j : α → ℕ}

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

private theorem Reads.addEq (h : Reads f) (k : Reads g) (l : Reads j) :
    Tests fun a => f a + g a = j a := by
  obtain ⟨_, hp, hf⟩ := h
  obtain ⟨_, hq, hg⟩ := k
  obtain ⟨_, hr, hj⟩ := l
  refine ⟨_, polyNatAdd hp hq hr, fun hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (hf hx), Option.some.inj (hg hx), Option.some.inj (hj hx)]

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

private theorem Reads.zip {u : α → List γ} {s : β → γ → Prop} (hl : Reads l) (hu : Reads u)
    (hs : Tests (fun x : β × γ => s x.1 x.2)) : Tests fun a => List.Forall₂ s (l a) (u a) := by
  classical
  obtain ⟨_, hp, h⟩ := hl
  obtain ⟨_, hq, k⟩ := hu
  obtain ⟨F, ht, t⟩ := hs
  refine ⟨_, polyAll2 (P := fun _ x y => F (delimit x ++ y))
    ((polyPack (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)).comp ht)
    (polyConst []) hp hq, ?_⟩
  intro x a hx
  rw [all2_decode (Q := fun b c => decide (s b c)) (h hx) (k hx) (fun _ _ _ _ hb hc =>
    Bool.eq_iff_iff.mpr ((t (pack_ok hb hc)).trans decide_eq_true_iff.symm))]
  simp [List.forall₂_iff_zip, Prod.forall]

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

/-! ### Applying the raw checks to the certificate -/

private theorem Reads.eqEdge {a b : α → Edge} (ha : Reads a) (hb : Reads b) :
    Tests fun x => a x = b x :=
  ((ha.fst.eq hb.fst).and ((ha.snd.fst.eq hb.snd.fst).and (ha.snd.snd.eq hb.snd.snd))).congr
    fun _ => by simp [Prod.ext_iff]

private theorem Reads.memEdge {a : α → Edge} {L : α → Edges} (ha : Reads a) (hL : Reads L) :
    Tests fun x => a x ∈ L x := by
  have h := hL.existsMem (r := fun x e => e = a x) (Reads.input.snd.eqEdge ha.pre)
  exact h.congr fun _ => by simp

private theorem Reads.memNat {a : α → ℕ} {L : α → List ℕ} (ha : Reads a) (hL : Reads L) :
    Tests fun x => a x ∈ L x := by
  have h := hL.existsMem (r := fun x e => e = a x) (Reads.input.snd.eq ha.pre)
  exact h.congr fun _ => by simp

private theorem Reads.cross {a : α → Edge} {S : α → List ℕ} (ha : Reads a) (hs : Reads S) :
    Tests fun x => Cross (S x) (a x) :=
  ((ha.fst.memNat hs).iff (ha.snd.fst.memNat hs)).neg

private theorem Reads.nodup {L : α → Edges} (hl : Reads L) : Tests fun x => (L x).Nodup :=
  hl.pairwise (s := (· ≠ ·)) (Reads.input.fst.eqEdge Reads.input.snd).neg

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

private theorem Reads.good {A B D : α → Edges} {a : α → Edge} {S : α → List ℕ}
    (ha : Reads a) (hs : Reads S) (hA : Reads A) (hB : Reads B) (hD : Reads D) :
    Tests fun x => GoodCut (A x) ((B x).filter (· ∉ D x)) (a x) (S x) := by
  have he : Reads (fun p : α × Edge => p.2) := Reads.input.snd
  have hc := he.cross hs.pre
  refine (ha.cross hs).and (Tests.and ?_ ?_)
  · exact hA.all (r := fun x b => Cross (S x) b → b = a x) (hc.imp (he.eqEdge ha.pre))
  · have h := hB.all (r := fun x b => b ∉ D x → Cross (S x) b → (a x).2.2 ≤ b.2.2)
      ((he.memEdge hD.pre).neg.imp (hc.imp (ha.pre.snd.snd.le he.snd.snd)))
    exact h.congr fun _ => by simp

private theorem Reads.trace {A : α → Edges} {W : α → Sums} (hA : Reads A) (hz : Reads f)
    (hw : Reads W) : Tests fun x => Trace (A x) (f x) (W x) := by
  have h : Reads (fun p : Edge × ℕ × ℕ => p) := Reads.input
  have k : Reads (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p) := Reads.input
  exact (hA.zip (s := fun e p => e.2.2 + p.2 = p.1) hw
    (h.fst.snd.snd.addEq h.snd.snd h.snd.fst)).and
    ((((Reads.const 0).pair hz).cons hw).zip (s := fun p q => p.2 = q.1) (hw.snoc (0, 0))
      (k.fst.snd.eq k.snd.fst))

end

private theorem polyCheck : Tests (fun p : Instance × Cert => check p.1 p.2) := by
  have h : Reads (fun p : Instance × Cert => p) := Reads.input
  have hn := h.fst.fst
  have hE := h.fst.snd.fst
  have hk := h.fst.snd.snd.fst
  have hK := h.fst.snd.snd.snd
  have hD := h.snd.fst
  have hT := h.snd.snd.fst
  have hC := h.snd.snd.snd.fst
  have hz := h.snd.snd.snd.snd.fst
  have hW := h.snd.snd.snd.snd.snd
  have he : Reads (fun p : (Instance × Cert) × Edge => p.2) := Reads.input.snd
  unfold check
  refine (hE.simple hn).and (((Reads.const 0).lt hK).and (hD.nodup.and (Tests.and ?_
    ((hD.count hk).and (hT.nodup.and (Tests.and ?_ (Tests.and ?_ (Tests.and ?_
      ((hK.le hz).and (hT.trace hz hW))))))))))
  · exact hD.all (r := fun x e => e ∈ x.1.2.1) (he.memEdge hE.pre)
  · exact hT.all (r := fun x e => e ∈ x.1.2.1 ∧ e ∉ x.2.1)
      ((he.memEdge hE.pre).and (he.memEdge hD.pre).neg)
  · exact ((Reads.const (0, 0, 0)).cons hT).count hn
  · apply hT.all (r := fun x e => ∃ s ∈ x.2.2.2.1,
      GoodCut x.2.2.1 (x.1.2.1.filter (· ∉ x.2.1)) e s)
    exact hC.pre.existsMem (r := fun (p : (Instance × Cert) × Edge) s =>
      GoodCut p.1.2.2.1 (p.1.1.2.1.filter (· ∉ p.1.2.1)) p.2 s)
      (he.pre.good Reads.input.snd hT.pre.pre hE.pre.pre hD.pre.pre)

/-- **MINIMUM SPANNING TREE DELETING K EDGES belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minimumSpanningTreeDeletingKEdges_mem_NP :
    minimumSpanningTreeDeletingKEdgesDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨F, hF, spec⟩ := polyCheck
  let verify (q : Bits × Bits) := (bitDecode (α := Instance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && F (delimit q.1 ++ q.2)
  have poly : IsPolyTime verify := by
    have nat := polyDecodable_nat
    have pair := polyDecodable_prod nat nat
    have edges := polyDecodable_list (polyDecodable_prod nat pair)
    have inst : PolyDecodable Instance := polyDecodable_prod nat (polyDecodable_prod edges pair)
    have cert : PolyDecodable Cert := polyDecodable_prod edges (polyDecodable_prod edges
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list nat))
        (polyDecodable_prod nat (polyDecodable_list pair))))
    have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ hx) (cert _ hw))
      ((polyPack hx hw).comp hF)) ?_
    rintro ⟨x, w⟩
    simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
      Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
      verify]
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, verify, poly, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [minimumSpanningTreeDeletingKEdgesDec, hx, verify]
  | some i =>
    simp only [minimumSpanningTreeDeletingKEdgesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      refine ⟨bitEncode c, by simpa using hl, ?_⟩
      simpa [verify, hx] using (spec (pack_ok hx (bitDecode_bitEncode c))).mpr hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        apply sound (c := c)
        exact (spec (pack_ok hx hw)).mp (by simpa [verify, hx, hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdges
