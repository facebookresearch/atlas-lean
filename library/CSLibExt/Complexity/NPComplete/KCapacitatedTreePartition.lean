/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KCapacitatedTreePartitionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to k-CAPACITATED TREE PARTITION

This module proves `satDec_polyManyOneRed_kCapacitatedTreePartition`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KCapacitatedTreePartition

open BoundedDiameterSpanningTree (BoundedDiameterSpanningTreeInstance endpoints)
open BitstringEncoding SimpleGraph

section Helpers

-- Free edges attach leaves to their prescribed hosts. Each group needs a paid link
-- to a hub, so the budget of one link per group forces a unique choice.
private abbrev Vertex (H S L : Type) := H ⊕ (S ⊕ L)

private abbrev hub {H S L : Type} : H → Vertex H S L := Sum.inl

private abbrev group {H S L : Type} : S → Vertex H S L := Sum.inr ∘ Sum.inl

private abbrev leaf {H S L : Type} : L → Vertex H S L := Sum.inr ∘ Sum.inr

private def hostVertex {H S L : Type} (host : L → H ⊕ S) (l : L) : Vertex H S L :=
  (host l).elim hub group

private abbrev Edge (V : Type) := V × V × ℕ

private def encodeEdge {V : Type} {n : ℕ} (label : V ≃ Fin n) (e : Edge V) : Edge ℕ :=
  ((label e.1).val, (label e.2.1).val, e.2.2)

private def edgeRel {V : Type} (E : List (Edge V)) (u v : V) : Prop :=
  ∃ w, (u, v, w) ∈ E

private def graph {V : Type} (E : List (Edge V)) : SimpleGraph V :=
  SimpleGraph.fromRel (edgeRel E)

private theorem graph_adj_iff {V : Type} {E : List (Edge V)} {u v : V} :
    (graph E).Adj u v ↔ u ≠ v ∧ (edgeRel E u v ∨ edgeRel E v u) :=
  SimpleGraph.fromRel_adj _ _ _

private theorem forest_adj_iff {V : Type} {n k K : ℕ} (label : V ≃ Fin n)
    (E : List (Edge V)) (u v : V) :
    (forest (n, E.map (encodeEdge label), k, K) (E.map (encodeEdge label))).Adj
      (label u) (label v) ↔ (graph E).Adj u v := by
  have hm (a b : V) :
      ((label a).val, (label b).val) ∈
        (E.map (encodeEdge label)).map (fun e => (e.1, e.2.1)) ↔ edgeRel E a b := by
    simp only [List.map_map, List.mem_map, Function.comp_apply, edgeRel]
    constructor
    · rintro ⟨⟨s, t, w⟩, he, heq⟩
      simp only [encodeEdge, Prod.mk.injEq, Fin.val_inj, Equiv.apply_eq_iff_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨w, he⟩
    · rintro ⟨w, he⟩
      exact ⟨(a, b, w), he, rfl⟩
  simp only [forest, Cslib.Complexity.Karp.edgeGraph, graph_adj_iff,
    SimpleGraph.fromRel_adj, hm, ne_eq, Equiv.apply_eq_iff_eq]

private theorem card_supp_eq {V W : Type} {G : SimpleGraph V} {G' : SimpleGraph W}
    (iso : G ≃g G') (v : V) :
    Nat.card (G.connectedComponentMk v).supp =
      Nat.card (G'.connectedComponentMk (iso v)).supp := by
  have h (u : V) :
      u ∈ (G.connectedComponentMk v).supp ↔
        iso u ∈ (G'.connectedComponentMk (iso v)).supp := by
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact ⟨fun r => r.map iso.toHom, fun r => by simpa using r.map iso.symm.toHom⟩
  exact Nat.card_congr (iso.toEquiv.subtypeEquiv h)

private theorem closed_of_reachable {V : Type} {G : SimpleGraph V} {P : V → Prop}
    (hP : ∀ ⦃a b⦄, G.Adj a b → P a → P b) {u v : V} (hr : G.Reachable u v) (hu : P u) : P v := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact hu
  | cons h _ ih => exact ih (hP h hu)

private theorem card_supp_le {V W : Type} [Finite V] {G : SimpleGraph V} {v : V}
    (f : W → V) (hf : Function.Injective f)
    (hm : ∀ w, G.Reachable v (f w)) :
    Nat.card W ≤ Nat.card (G.connectedComponentMk v).supp := by
  let g (w : W) : (G.connectedComponentMk v).supp :=
    ⟨f w, (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr (hm w).symm)⟩
  exact Nat.card_le_card_of_injective g fun _ _ h => hf (congrArg Subtype.val h)

private theorem card_supp_le_of_closed {V W : Type} [Finite W] {G : SimpleGraph V} {v : V}
    (f : W → V) (hv : v ∈ Set.range f)
    (hcl : ∀ ⦃a b⦄, G.Adj a b → a ∈ Set.range f → b ∈ Set.range f) :
    Nat.card (G.connectedComponentMk v).supp ≤ Nat.card W := by
  classical
  have hr (u : (G.connectedComponentMk v).supp) : ∃ w, f w = u.val :=
    closed_of_reachable hcl ((G.connectedComponentMk v).reachable_of_mem_supp
      (by simp) u.property) hv
  let pick (u : (G.connectedComponentMk v).supp) := (hr u).choose
  have hp (u : (G.connectedComponentMk v).supp) : f (pick u) = u.val := (hr u).choose_spec
  exact Nat.card_le_card_of_injective pick fun a b he => Subtype.ext
    ((hp a).symm.trans ((congrArg f he).trans (hp b)))

private theorem feasible_of_list {V : Type} {n k K : ℕ} (label : V ≃ Fin n)
    {F E : List (Edge V)} (hFE : F.Sublist E)
    (hcard : ∀ v, k ≤ Nat.card ((graph F).connectedComponentMk v).supp)
    (hweight : (F.map fun e => e.2.2).sum ≤ K) :
    KCapacitatedTreePartitionFeasible (n, E.map (encodeEdge label), k, K) := by
  classical
  obtain ⟨G, hGF, hacyc, hreach⟩ := (graph F).exists_isAcyclic_reachable_eq_le
  let F' := F.filter fun e => decide (G.Adj e.1 e.2.1)
  have hsub : F'.Sublist F := List.filter_sublist
  have hgraph : graph F' = G := by
    ext u v
    rw [graph_adj_iff]
    constructor
    · rintro ⟨-, ⟨w, hw⟩ | ⟨w, hw⟩⟩
      · exact of_decide_eq_true (List.mem_filter.mp hw).2
      · exact (of_decide_eq_true (List.mem_filter.mp hw).2 : G.Adj v u).symm
    · intro ha
      obtain ⟨hne', ⟨w, hw⟩ | ⟨w, hw⟩⟩ := graph_adj_iff.mp (hGF ha)
      · exact ⟨hne', Or.inl ⟨w, List.mem_filter.mpr ⟨hw, decide_eq_true ha⟩⟩⟩
      · exact ⟨hne', Or.inr ⟨w, List.mem_filter.mpr ⟨hw, decide_eq_true ha.symm⟩⟩⟩
  let iso : graph F' ≃g forest (n, E.map (encodeEdge label), k, K) (F'.map (encodeEdge label)) :=
    ⟨label, fun {u v} => forest_adj_iff (k := k) (K := K) label F' u v⟩
  refine ⟨F'.map (encodeEdge label), (hsub.trans hFE).map _, ?_, ?_, ?_⟩
  · rw [← iso.isAcyclic_iff, hgraph]
    exact hacyc
  · intro v
    obtain ⟨u, rfl⟩ := label.surjective v
    change k ≤ Nat.card ((forest (_, _, _, _) _).connectedComponentMk (iso u)).supp
    rw [← card_supp_eq iso u, hgraph]
    have hs : (G.connectedComponentMk u).supp = ((graph F).connectedComponentMk u).supp := by
      ext w
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, hreach]
    rw [hs]
    exact hcard u
  · rw [List.map_map]
    change (F'.map fun e => e.2.2).sum ≤ K
    exact ((hsub.map (fun e => e.2.2)).sum_le_sum fun _ _ => Nat.zero_le _).trans hweight

variable {H S L : Type}

private def links (ss : List S) (ls : List L) (host : L → H ⊕ S) (choices : S → List H) :
    List (Edge (Vertex H S L)) :=
  (ls.map fun l => (leaf l, hostVertex host l, 0)) ++
    (ss.flatMap fun s => (choices s).map fun h => (group s, hub h, 1))

private theorem mem_links {ss : List S} {ls : List L}
    {host : L → H ⊕ S} {choices : S → List H} {e : Edge (Vertex H S L)} :
    e ∈ links ss ls host choices ↔
      (∃ l ∈ ls, e = (leaf l, hostVertex host l, 0)) ∨
        (∃ s ∈ ss, ∃ h ∈ choices s, e = (group s, hub h, 1)) := by
  simp only [links, List.mem_append, List.mem_map, List.mem_flatMap, eq_comm]

private def groupIndex : Vertex H S L → Option S
  | .inr (.inl s) => some s
  | _ => none

private def picked (F : List (Edge (Vertex H S L))) : List S :=
  F.filterMap fun e => groupIndex e.1

private theorem picked_length {ss : List S} {ls : List L} {host : L → H ⊕ S}
    {choices : S → List H} {F : List (Edge (Vertex H S L))}
    (hF : F ⊆ links ss ls host choices) :
    (picked F).length = (F.map fun e => e.2.2).sum := by
  induction F with
  | nil => rfl
  | cons e F ih =>
    have he := mem_links.mp (hF (List.mem_cons_self ..))
    have ht := ih (fun _ hm => hF (List.mem_cons_of_mem _ hm))
    obtain ⟨l, -, rfl⟩ | ⟨s, -, h, -, rfl⟩ := he
    · change (picked F).length = 0 + (F.map fun e => e.2.2).sum
      simpa only [Nat.zero_add] using ht
    · change (s :: picked F).length = 1 + (F.map fun e => e.2.2).sum
      simp only [List.length_cons, ht, Nat.add_comm]

private theorem exists_link {ss : List S} {ls : List L} {host : L → H ⊕ S}
    {choices : S → List H} {F : List (Edge (Vertex H S L))} {k : ℕ}
    (hF : F ⊆ links ss ls host choices)
    (hcard : ∀ v, k ≤ Nat.card ((graph F).connectedComponentMk v).supp)
    (hsmall : ∀ s, Nat.card (Option {l // host l = Sum.inr s}) < k) [Finite L] (s : S) :
    ∃ h, (group s, hub h, 1) ∈ F := by
  by_contra hn
  let region : Option {l // host l = Sum.inr s} → Vertex H S L :=
    fun o => o.elim (group s) (fun l => leaf l.val)
  have hm (v : Vertex H S L) :
      v ∈ Set.range region ↔ v = group s ∨ ∃ l, host l = Sum.inr s ∧ v = leaf l := by
    constructor
    · rintro ⟨(_ | l), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨l.val, l.property, rfl⟩
    · rintro (rfl | ⟨l, h, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨l, h⟩, rfl⟩
  have hclosed (u v : Vertex H S L) (w : ℕ) (he : (u, v, w) ∈ F) :
      (u ∈ Set.range region → v ∈ Set.range region) ∧
        (v ∈ Set.range region → u ∈ Set.range region) := by
    obtain ⟨l, -, heq⟩ | ⟨t, -, h, -, heq⟩ := mem_links.mp (hF he)
    · cases heq
      cases hh : host l <;>
        simp [hm, hostVertex, hh, hub, group, leaf, Function.comp_def]
    · cases heq
      have hts : t ≠ s := fun hts => hn ⟨h, hts ▸ he⟩
      simp [hm, hub, group, leaf, hts]
  have hc := card_supp_le_of_closed region (v := group s) ⟨none, rfl⟩ (by
    intro u v ha
    obtain ⟨-, ⟨w, he⟩ | ⟨w, he⟩⟩ := graph_adj_iff.mp ha
    · exact (hclosed u v w he).1
    · exact (hclosed v u w he).2)
  exact ((hcard _).trans hc).not_gt (hsmall s)

private def root (host : L → H ⊕ S) (assign : S → H) : Vertex H S L → H
  | .inl h => h
  | .inr (.inl s) => assign s
  | .inr (.inr l) => (host l).elim id assign

private theorem root_host (host : L → H ⊕ S) (assign : S → H) (l : L) :
    root host assign (hostVertex host l) = root host assign (leaf l) := by
  cases h : host l <;> simp [root, hostVertex, h, hub, group, leaf, Function.comp_def]

private theorem assignment_of_feasible {ss : List S} {ls : List L}
    {host : L → H ⊕ S} {choices : S → List H} {n k : ℕ}
    [Finite L] [Fintype S] (label : Vertex H S L ≃ Fin n)
    (hsmall : ∀ s, Nat.card (Option {l // host l = Sum.inr s}) < k)
    (hf : KCapacitatedTreePartitionFeasible
      (n, (links ss ls host choices).map (encodeEdge label), k, Fintype.card S)) :
    ∃ assign : S → H, (∀ s, assign s ∈ choices s) ∧
      ∀ h, k ≤ Nat.card {v // root host assign v = h} := by
  classical
  obtain ⟨_, hf, -, hc, hw⟩ := hf
  obtain ⟨F, hsub, rfl⟩ := List.sublist_map_iff.mp hf
  let iso : graph F ≃g forest
      (n, (links ss ls host choices).map (encodeEdge label), k, Fintype.card S)
      (F.map (encodeEdge label)) :=
    ⟨label, fun {u v} => forest_adj_iff (k := k) (K := Fintype.card S) label F u v⟩
  have hc' (v : Vertex H S L) : k ≤ Nat.card ((graph F).connectedComponentMk v).supp := by
    rw [card_supp_eq iso]
    exact hc (label v)
  have hlinks := exists_link hsub.subset hc' hsmall
  choose assign ha using hlinks
  have hlen : (picked F).length ≤ Fintype.card S := by
    rw [picked_length hsub.subset]
    rw [List.map_map] at hw
    exact hw
  have hall (s : S) : s ∈ picked F := by
    exact List.mem_filterMap.mpr ⟨_, ha s, rfl⟩
  have heq : (picked F).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun s => by simpa using hall s
  have hnd : (picked F).Nodup := by
    have hs := (List.dedup_sublist (picked F)).eq_of_length_le (by
      rw [← List.card_toFinset, heq, Finset.card_univ]
      exact hlen)
    exact hs ▸ List.nodup_dedup _
  have hu {s : S} {h : H} (he : (group s, hub h, 1) ∈ F) : h = assign s := by
    let R (e f : Edge (Vertex H S L)) : Prop :=
      e = f ∨ ∀ t, groupIndex e.1 = some t → groupIndex f.1 = some t → False
    have hp : F.Pairwise (fun e f => ∀ t, groupIndex e.1 = some t →
        ∀ t', groupIndex f.1 = some t' → t ≠ t') :=
      List.pairwise_filterMap.mp hnd
    have hR := List.Pairwise.forall_of_forall_of_flip (R := R)
      (fun _ _ => Or.inl rfl)
      (hp.imp fun h' => Or.inr fun t ht ht' => h' t ht t ht' rfl)
      (hp.imp fun h' => Or.inr fun t ht ht' => h' t ht' t ht rfl)
      he (ha s)
    have heq := hR.resolve_right (fun hn => hn s rfl rfl)
    simpa [hub] using congrArg (fun e => e.2.1) heq
  have hroot {u v : Vertex H S L} (hadj : (graph F).Adj u v) :
      root host assign u = root host assign v := by
    have horient (a b : Vertex H S L) (w : ℕ) (he : (a, b, w) ∈ F) :
        root host assign a = root host assign b := by
      obtain ⟨l, -, heq⟩ | ⟨s, -, h, -, heq⟩ := mem_links.mp (hsub.subset he)
      · cases heq
        exact (root_host host assign l).symm
      · cases heq
        exact (hu he).symm
    obtain ⟨-, ⟨w, he⟩ | ⟨w, he⟩⟩ := graph_adj_iff.mp hadj
    · exact horient u v w he
    · exact (horient v u w he).symm
  refine ⟨assign, fun s => ?_, fun h => ?_⟩
  · have hm := mem_links.mp (hsub.subset (ha s))
    exact (show s ∈ ss ∧ assign s ∈ choices s by
      simpa [hub, group, leaf, Function.comp_def, hostVertex] using hm).2
  · let : Finite (Vertex H S L) := Finite.of_equiv (Fin n) label.symm
    let f (v : (graph F |>.connectedComponentMk (hub h)).supp) :
        {w // root host assign w = h} :=
      ⟨v.val, closed_of_reachable (P := fun w => root host assign w = h)
        (fun _ _ e eq => (hroot e).symm.trans eq)
        (((graph F).connectedComponentMk (hub h)).reachable_of_mem_supp
          (u := hub h) (v := v.val) (by simp) v.property) rfl⟩
    exact (hc' (hub h)).trans (Nat.card_le_card_of_injective f fun a b hab =>
      Subtype.ext (show a.val = b.val from congrArg (fun w => w.val) hab))

private theorem feasible_of_assignment {ss : List S} {ls : List L}
    {host : L → H ⊕ S} {choices : S → List H} {n k : ℕ} [Fintype S]
    (label : Vertex H S L ≃ Fin n) (hss : ss.Nodup) (hall : ∀ s, s ∈ ss)
    (hll : ∀ l, l ∈ ls)
    (assign : S → H) (ha : ∀ s, assign s ∈ choices s)
    (hc : ∀ h, k ≤ Nat.card {v // root host assign v = h}) :
    KCapacitatedTreePartitionFeasible
      (n, (links ss ls host choices).map (encodeEdge label), k, Fintype.card S) := by
  classical
  let F : List (Edge (Vertex H S L)) := (ls.map fun l => (leaf l, hostVertex host l, 0)) ++
    ss.map fun s => (group s, hub (assign s), 1)
  have hsub : F.Sublist (links ss ls host choices) := by
    apply List.Sublist.append (List.Sublist.refl _)
    clear hss hall
    induction ss with
    | nil => exact List.Sublist.slnil
    | cons s ss ih =>
      simp only [List.map_cons, List.flatMap_cons]
      have hm : (group s, hub (assign s), 1) ∈
          (choices s).map (fun h => ((group s, hub h, 1) : Edge (Vertex H S L))) :=
        List.mem_map.mpr ⟨_, ha s, rfl⟩
      exact (List.singleton_sublist.mpr hm).append ih
  have hwalk (v : Vertex H S L) : (graph F).Reachable v (hub (root host assign v)) := by
    have hs (s : S) : (graph F).Adj (group s) (hub (assign s)) := by
      apply graph_adj_iff.mpr
      refine ⟨by simp [hub, group], Or.inl ⟨1, ?_⟩⟩
      exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hall s, rfl⟩)
    rcases v with h | s | l
    · exact SimpleGraph.Reachable.refl _
    · exact (hs s).reachable
    · have hl : (graph F).Adj (leaf l) (hostVertex host l) := by
        apply graph_adj_iff.mpr
        refine ⟨?_, Or.inl ⟨0, List.mem_append_left _ (List.mem_map.mpr ⟨l, hll l, rfl⟩)⟩⟩
        cases hh : host l <;> simp [hostVertex, hh, hub, group, leaf, Function.comp_def]
      cases hh : host l with
      | inl h => simpa [hostVertex, root, hh, hub, leaf, Function.comp_def] using hl.reachable
      | inr s =>
        exact (show (graph F).Reachable (leaf l) (group s) from
          by simpa [hostVertex, hh] using hl.reachable).trans
            (by simpa [root, hh] using (hs s).reachable)
  refine feasible_of_list label hsub (fun v => (hc (root host assign v)).trans ?_) ?_
  · let : Finite (Vertex H S L) := Finite.of_equiv (Fin n) label.symm
    apply card_supp_le Subtype.val Subtype.val_injective
    intro w
    have he := (hwalk w.val).symm
    rw [w.property] at he
    exact (hwalk v).trans he
  · have hss' : ss.toFinset = Finset.univ := Finset.eq_univ_of_forall fun s => by
      simpa using hall s
    have hlen : ss.length = Fintype.card S := by
      rw [← List.toFinset_card_of_nodup hss, hss', Finset.card_univ]
    simp [F, List.map_map, Function.comp_def, hlen]

private def level : Vertex H S L → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private theorem links_wellFormed {ss : List S} {ls : List L}
    {host : L → H ⊕ S} {choices : S → List H} {n k K : ℕ}
    (label : Vertex H S L ≃ Fin n) (hs : ss.Nodup) (hl : ls.Nodup)
    (hc : ∀ s, (choices s).Nodup) (hk : 0 < k) (hK : 0 < K) :
    WellFormed (n, (links ss ls host choices).map (encodeEdge label), k, K) := by
  let ep (e : Edge (Vertex H S L)) := ((label e.1).val, (label e.2.1).val)
  simp only [WellFormed, endpoints, List.map_map, Function.comp_def, encodeEdge]
  change (((links ss ls host choices).map ep).Nodup ∧
    ∀ e ∈ (links ss ls host choices).map ep,
      e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ (links ss ls host choices).map ep) ∧
    0 < k ∧ 0 < K
  have hd {e : Edge (Vertex H S L)} (he : e ∈ links ss ls host choices) :
      level e.2.1 < level e.1 := by
    obtain ⟨l, -, rfl⟩ | ⟨s, -, h, -, rfl⟩ := mem_links.mp he
    · cases hh : host l <;> simp [level, hostVertex, hh, leaf, hub, group, Function.comp_def]
    · exact Nat.zero_lt_one
  have heq {e f : Edge (Vertex H S L)} (h : ep e = ep f) : e.1 = f.1 ∧ e.2.1 = f.2.1 := by
    have hh := Prod.mk.inj h
    exact ⟨label.injective (Fin.ext hh.1), label.injective (Fin.ext hh.2)⟩
  refine ⟨⟨?_, ?_⟩, hk, hK⟩
  · rw [links, List.map_append, List.map_flatMap, List.nodup_append]
    refine ⟨?_, List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [List.map_map]
      refine hl.map ?_
      intro a b hab
      simpa [leaf, Function.comp_def] using (heq hab).1
    · intro s _
      rw [List.map_map]
      refine (hc s).map ?_
      intro a b hab
      simpa [hub] using (heq hab).2
    · refine hs.imp fun {a b} hab e he hf => ?_
      obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he
      obtain ⟨e₂, he₂, heq'⟩ := List.mem_map.mp hf
      obtain ⟨h₁, -, rfl⟩ := List.mem_map.mp he₁
      obtain ⟨h₂, -, rfl⟩ := List.mem_map.mp he₂
      exact hab (by simpa [group, Function.comp_def] using (heq heq').1.symm)
    · intro e he f hf hef
      obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp he
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl₁
      obtain ⟨s, -, hm⟩ := List.mem_flatMap.mp hf
      obtain ⟨e', hm', rfl⟩ := List.mem_map.mp hm
      obtain ⟨h, -, rfl⟩ := List.mem_map.mp hm'
      simpa [leaf, group, Function.comp_def] using (heq hef).1
  · intro e he
    change e ∈ (links ss ls host choices).map ep at he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    refine ⟨(label _).isLt, (label _).isLt, ?_, ?_⟩
    · intro h
      have h' : f.1 = f.2.1 := label.injective (Fin.ext h)
      exact (hd hf).ne (congrArg level h').symm
    · intro hm
      change _ ∈ (links ss ls host choices).map ep at hm
      obtain ⟨g, hg, he⟩ := List.mem_map.mp hm
      have h1 : g.1 = f.2.1 := label.injective (Fin.ext (congrArg Prod.fst he))
      have h2 : g.2.1 = f.1 := label.injective (Fin.ext (congrArg Prod.snd he))
      have hd' := hd hg
      rw [h1, h2] at hd'
      exact (hd hf).asymm hd'

-- Two bundles can occupy at most two of the three hubs at each source vertex.
-- A hub with no bundle has to take every token available to it. Adjacent vertices
-- share a token for each color, so their hubs without bundles must differ in color.
private abbrev ColorHub (n : ℕ) := Fin n × Fin 3

private abbrev Hubs (n : ℕ) := ColorHub n ⊕ Fin 1

private abbrev Bundle (n : ℕ) := Fin n × Fin 2

private abbrev Token (n : ℕ) := Fin n × Fin (n + 1) × Fin 3

private abbrev Groups (n : ℕ) := Bundle n ⊕ Token n

private abbrev Leaves (n : ℕ) := (Fin n × Fin 2 × Fin n) ⊕ Fin (n + 1)

private abbrev trash {n : ℕ} : Hubs n := .inr 0

private def place {n : ℕ} : Leaves n → Hubs n ⊕ Groups n
  | .inl (v, b, _) => .inr (.inl (v, b))
  | .inr _ => .inl trash

private def pairs (m n : ℕ) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap fun i => (List.finRange n).map fun j => (i, j)

private def triples (m n k : ℕ) : List (Fin m × Fin n × Fin k) :=
  (List.finRange m).flatMap fun i => (pairs n k).map fun jk => (i, jk)

private theorem pairs_mem (m n : ℕ) (e : Fin m × Fin n) : e ∈ pairs m n := by
  obtain ⟨i, j⟩ := e
  simp [pairs]

private theorem triples_mem (m n k : ℕ) (e : Fin m × Fin n × Fin k) : e ∈ triples m n k := by
  obtain ⟨i, jk⟩ := e
  simp [triples, pairs_mem]

private theorem pairs_nodup (m n : ℕ) : (pairs m n).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => (List.nodup_finRange n).map ?_, ?_⟩
  · exact fun _ _ h => congrArg Prod.snd h
  · refine (List.nodup_finRange m).imp fun {i j} hij e he he' => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨b, -, h⟩ := List.mem_map.mp he'
    exact hij (congrArg Prod.fst h).symm

private theorem triples_nodup (m n k : ℕ) : (triples m n k).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => (pairs_nodup n k).map ?_, ?_⟩
  · exact fun _ _ h => congrArg Prod.snd h
  · refine (List.nodup_finRange m).imp fun {i j} hij e he he' => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨b, -, h⟩ := List.mem_map.mp he'
    exact hij (congrArg Prod.fst h).symm

private def groups (n : ℕ) : List (Groups n) :=
  (pairs n 2).map Sum.inl ++ (triples n (n + 1) 3).map Sum.inr

private def leaves (n : ℕ) : List (Leaves n) :=
  (triples n 2 n).map Sum.inl ++ (List.finRange (n + 1)).map Sum.inr

private theorem mem_groups {n : ℕ} (s : Groups n) : s ∈ groups n := by
  cases s <;> simp [groups, pairs_mem, triples_mem]

private theorem mem_leaves {n : ℕ} (s : Leaves n) : s ∈ leaves n := by
  cases s <;> simp [leaves, triples_mem]

private theorem nodup_groups (n : ℕ) : (groups n).Nodup := by
  exact List.nodup_append.mpr ⟨(pairs_nodup ..).map Sum.inl_injective,
    (triples_nodup ..).map Sum.inr_injective, by simp⟩

private theorem nodup_leaves (n : ℕ) : (leaves n).Nodup := by
  exact List.nodup_append.mpr ⟨(triples_nodup ..).map Sum.inl_injective,
    (List.nodup_finRange _).map Sum.inr_injective, by simp⟩

private def choices {n : ℕ} (adj : ℕ → ℕ → Bool) : Groups n → List (Hubs n)
  | .inl (v, _) => (List.finRange 3).map fun c => .inl (v, c)
  | .inr (v, j, c) => trash ::
    if adj v.val j.val then
      if h : j.val < n ∧ v.val < j.val then [.inl (v, c), .inl (⟨j.val, h.1⟩, c)]
      else if j.val < v.val then [] else [.inl (v, c)]
    else [.inl (v, c)]

private theorem nodup_choices {n : ℕ} (adj : ℕ → ℕ → Bool) (s : Groups n) :
    (choices adj s).Nodup := by
  rcases s with ⟨v, b⟩ | ⟨v, j, c⟩
  · unfold choices
    refine (List.nodup_finRange 3).map ?_
    intro a b h
    simpa using h
  · simp only [choices]
    split
    · split
      · rename_i h
        have hne : v ≠ (⟨j.val, h.1⟩ : Fin n) := fun e =>
          h.2.ne (congrArg Fin.val e)
        simp [hne]
      · split <;> simp
    · simp

private def slot {n : ℕ} (adj : ℕ → ℕ → Bool) (v : Fin n) (j : Fin (n + 1)) (c : Fin 3) :
    Token n :=
  if h : adj v.val j.val = true ∧ j.val < v.val then
    (⟨j.val, h.2.trans v.isLt⟩, v.castSucc, c)
  else (v, j, c)

private theorem slot_inj {n : ℕ} (adj : ℕ → ℕ → Bool) (v : Fin n) (c : Fin 3) :
    Function.Injective (fun j => slot adj v j c) := by
  intro a b hab
  change slot adj v a c = slot adj v b c at hab
  unfold slot at hab
  split at hab <;> split at hab
  · exact Fin.ext (congrArg (fun t : Token n => t.1.val) hab)
  · rename_i ha _
    exact (ha.2.ne (congrArg (fun t : Token n => t.1.val) hab)).elim
  · rename_i _ hb
    exact (hb.2.ne (congrArg (fun t : Token n => t.1.val) hab).symm).elim
  · exact congrArg (fun t : Token n => t.2.1) hab

private theorem slot_eligible {n : ℕ} {adj : ℕ → ℕ → Bool}
    (hsym : ∀ i j, adj i j = adj j i) (v : Fin n) (j : Fin (n + 1)) (c : Fin 3) :
    Sum.inl (v, c) ∈ choices adj (.inr (slot adj v j c)) := by
  unfold slot
  split
  · rename_i h
    have he : adj j.val v.val = true := (hsym _ _).trans h.1
    simp [choices, he, v.isLt, h.2]
  · rename_i h
    by_cases he : adj v.val j.val = true
    · have hn : ¬ j.val < v.val := fun hl => h ⟨he, hl⟩
      by_cases hj : j.val < n ∧ v.val < j.val <;> simp [choices, he, hj, hn]
    · simp [choices, he]

private theorem eligible_slot {n : ℕ} {adj : ℕ → ℕ → Bool}
    (hsym : ∀ i j, adj i j = adj j i) {v : Fin n} {c : Fin 3} {t : Token n}
    (ht : Sum.inl (v, c) ∈ choices adj (.inr t)) : ∃ j, slot adj v j c = t := by
  obtain ⟨a, b, d⟩ := t
  simp only [choices, List.mem_cons, reduceCtorEq, false_or] at ht
  split at ht
  · rename_i hadj
    split at ht
    · rename_i h
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨b, dite_eq_right (fun hm => h.2.asymm hm.2)⟩
      · exact ⟨a.castSucc, by simp [slot, ← hsym a.val b.val, hadj, h.2]⟩
    · split at ht
      · simp at ht
      · rename_i h
        simp only [List.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        exact ⟨b, dite_eq_right (fun hm => h hm.2)⟩
  · rename_i h
    simp only [List.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact ⟨b, dite_eq_right (fun hm => h hm.1)⟩

private theorem slot_shared {n : ℕ} {adj : ℕ → ℕ → Bool} {u v : Fin n}
    (huv : u.val < v.val) (he : adj v.val u.val = true) (c : Fin 3) :
    slot adj u v.castSucc c = slot adj v u.castSucc c := by
  simp [slot, he, huv, huv.asymm]

private theorem slot_disjoint {n : ℕ} {adj : ℕ → ℕ → Bool} {color : Fin n → Fin 3}
    (hc : ∀ u v : Fin n, adj u.val v.val = true → color u ≠ color v)
    {u v : Fin n} {i j : Fin (n + 1)}
    (he : slot adj u i (color u) = slot adj v j (color v)) : u = v := by
  unfold slot at he
  split at he <;> split at he
  · exact Fin.ext (congrArg (fun t : Token n => t.2.1.val) he)
  · rename_i hu _
    have hv : i.val = v.val := congrArg (fun t : Token n => t.1.val) he
    exact (hc u v (hv ▸ hu.1) (congrArg (fun t : Token n => t.2.2) he)).elim
  · rename_i _ hv
    have hu : u.val = j.val := congrArg (fun t : Token n => t.1.val) he
    exact (hc v u (hu.symm ▸ hv.1) (congrArg (fun t : Token n => t.2.2) he).symm).elim
  · exact congrArg Prod.fst he

private theorem card_region_small {n : ℕ} (s : Groups n) :
    Nat.card (Option {l : Leaves n // place l = Sum.inr s}) < n + 2 := by
  let f : {l : Leaves n // place l = Sum.inr s} → Fin n := fun l =>
    match l.val, l.property with
    | .inl (_, _, j), _ => j
  have hi : Function.Injective f := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ h
    · obtain ⟨u, u', j⟩ := a
      obtain ⟨v, v', i⟩ := b
      have hp : u = v ∧ u' = v' := by simpa [place] using ha.trans hb.symm
      obtain ⟨rfl, rfl⟩ := hp
      have hji : j = i := h
      subst i
      rfl
    · cases hb
    · cases ha
    · cases ha
  have h := Nat.card_le_card_of_injective f hi
  rw [Finite.card_option, Nat.card_fin] at *
  omega

private theorem covered_of_card {V W : Type} [Finite W] {P : V → Prop} (f : W → V)
    (hr : ∀ v, P v → v ∈ Set.range f)
    (hc : Nat.card W ≤ Nat.card {v // P v}) (w : W) : P (f w) := by
  classical
  have ht (v : {v // P v}) : ∃ w, f w = v.val := hr v.val v.property
  let g (v : {v // P v}) := (ht v).choose
  have hg (v : {v // P v}) : f (g v) = v.val := (ht v).choose_spec
  have hi : Function.Injective g := by
    intro a b he
    apply Subtype.ext
    rw [← hg a, ← hg b, he]
  obtain ⟨v, rfl⟩ := (hi.bijective_of_nat_card_le hc).2 w
  exact hg v ▸ v.property

private theorem card_fiber {V W H' : Type} [Finite V] (r : V → H') (h : H') (f : W → V)
    (hf : Function.Injective f) (he : ∀ w, r (f w) = h) :
    Nat.card W ≤ Nat.card {v // r v = h} :=
  Nat.card_le_card_of_injective (fun w => ⟨f w, he w⟩)
    (fun _ _ eq => hf (congrArg Subtype.val eq))

private theorem bundle_mem {n : ℕ} (adj : ℕ → ℕ → Bool) (b : Bundle n) (c : Fin 3) :
    Sum.inl (b.1, c) ∈ choices adj (.inl b) := by
  obtain ⟨u, i⟩ := b
  simp [choices]

private theorem bundle_choice {n : ℕ} {adj : ℕ → ℕ → Bool} {b : Bundle n} {h : Hubs n}
    (hh : h ∈ choices adj (.inl b)) : ∃ c, h = Sum.inl (b.1, c) := by
  obtain ⟨u, i⟩ := b
  simpa [choices, eq_comm] using hh

private theorem color_of_assignment {n : ℕ} {adj : ℕ → ℕ → Bool}
    (hsym : ∀ i j, adj i j = adj j i)
    (hnl : ∀ v : Fin n, adj v.val v.val = false)
    (assign : Groups n → Hubs n) (ha : ∀ s, assign s ∈ choices adj s)
    (hcard : ∀ h, n + 2 ≤ Nat.card {v // root place assign v = h}) :
    ∃ color : Fin n → Fin 3, ∀ u v : Fin n, adj u.val v.val = true → color u ≠ color v := by
  classical
  have hb (v : Fin n) (i : Fin 2) : ∃ c, assign (.inl (v, i)) = Sum.inl (v, c) :=
    bundle_choice (ha _)
  choose used hused using hb
  have hx : ∀ v, ∃ c : Fin 3, ∀ i, used v i ≠ c := by
    intro v
    have hthree : ∀ a b : Fin 3, ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by decide
    obtain ⟨c, h₀, h₁⟩ := hthree (used v 0) (used v 1)
    exact ⟨c, fun i => by fin_cases i <;> assumption⟩
  choose color hcolor using hx
  have hno (v : Fin n) (b : Bundle n) : assign (.inl b) ≠ Sum.inl (v, color v) := by
    rcases b with ⟨u, i⟩
    rw [hused u i]
    rintro he
    obtain ⟨rfl, hc⟩ : u = v ∧ used u i = color v := by simpa using he
    exact hcolor u i hc
  have hslots (v : Fin n) (j : Fin (n + 1)) :
      assign (.inr (slot adj v j (color v))) = Sum.inl (v, color v) := by
    let f : Option (Fin (n + 1)) → Vertex (Hubs n) (Groups n) (Leaves n) :=
      fun o => o.elim (hub (.inl (v, color v))) (fun i => group (.inr (slot adj v i (color v))))
    have hf (w : Vertex (Hubs n) (Groups n) (Leaves n))
        (hw : root place assign w = Sum.inl (v, color v)) : w ∈ Set.range f := by
      rcases w with h | s | l
      · change h = Sum.inl (v, color v) at hw
        exact ⟨none, congrArg hub hw.symm⟩
      · rcases s with b | t
        · exact (hno v b hw).elim
        · have hm := ha (.inr t)
          change assign (.inr t) = Sum.inl (v, color v) at hw
          rw [hw] at hm
          obtain ⟨i, hi⟩ := eligible_slot hsym hm
          exact ⟨some i, congrArg (group ∘ Sum.inr) hi⟩
      · rcases l with ⟨u, i, j⟩ | i
        · exact (hno v (u, i) hw).elim
        · cases hw
    exact covered_of_card f hf (by
      rw [Finite.card_option, Nat.card_fin]
      exact hcard _) (some j)
  refine ⟨color, fun u v he heq => ?_⟩
  have huv : u ≠ v := by
    rintro rfl
    rw [hnl] at he
    cases he
  have hlt (a b : Fin n) (hab : a.val < b.val) (h : adj b.val a.val = true)
      (hc : color a = color b) : False := by
    have h₁ := hslots a b.castSucc
    have h₂ := hslots b a.castSucc
    rw [← hc, ← slot_shared hab h] at h₂
    exact hab.ne (congrArg (fun h : Hubs n => h.elim (fun x : ColorHub n => x.1.val) (fun _ => 0))
      (h₁.symm.trans h₂))
  rcases lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with h | h
  · exact hlt u v h ((hsym _ _).trans he) heq
  · exact hlt v u h he heq.symm

private theorem assignment_of_color {n : ℕ} {adj : ℕ → ℕ → Bool}
    (hsym : ∀ i j, adj i j = adj j i) (color : Fin n → Fin 3)
    (hc : ∀ u v : Fin n, adj u.val v.val = true → color u ≠ color v) :
    ∃ assign : Groups n → Hubs n, (∀ s, assign s ∈ choices adj s) ∧
      ∀ h, n + 2 ≤ Nat.card {v // root place assign v = h} := by
  classical
  let alt (c : Fin 3) (b : Fin 2) : Fin 3 := if b = 0 then c + 1 else c + 2
  let used (t : Token n) : Prop := ∃ v : Fin n, ∃ j, slot adj v j (color v) = t
  let assign : Groups n → Hubs n
    | .inl (v, b) => .inl (v, alt (color v) b)
    | .inr t => if h : used t then .inl (h.choose, color h.choose) else trash
  have hslot (v : Fin n) (j : Fin (n + 1)) :
      assign (.inr (slot adj v j (color v))) = Sum.inl (v, color v) := by
    have h : used (slot adj v j (color v)) := ⟨v, j, rfl⟩
    obtain ⟨j', hj'⟩ := h.choose_spec
    have heq := slot_disjoint hc hj'
    simp only [assign, dite_eq_left h, heq]
  refine ⟨assign, ?_, ?_⟩
  · rintro (b | t)
    · exact bundle_mem adj b _
    · by_cases h : used t
      · obtain ⟨j, hj⟩ := h.choose_spec
        simp only [assign, dite_eq_left h]
        exact (congrArg (fun t => Sum.inl (h.choose, color h.choose) ∈ choices adj (.inr t)) hj).mp
          (slot_eligible hsym h.choose j (color h.choose))
      · simp only [assign, dite_eq_right h]
        obtain ⟨v, j, c⟩ := t
        simp [choices]
  · rintro (⟨v, c⟩ | z)
    · by_cases he : color v = c
      · subst c
        let f : Option (Fin (n + 1)) → Vertex (Hubs n) (Groups n) (Leaves n) :=
          fun o => o.elim (hub (.inl (v, color v))) (fun i => group (.inr (slot adj v i (color v))))
        have hi : Function.Injective f := by
          intro a b hab
          cases a <;> cases b <;>
            simp_all [f, hub, group, (slot_inj adj v (color v)).eq_iff]
        have h := card_fiber (root place assign) (Sum.inl (v, color v)) f hi (by
          intro j
          cases j with
          | none => rfl
          | some j => exact hslot v j)
        simpa only [Finite.card_option, Nat.card_fin] using h
      · have hAlt : ∀ a b : Fin 3, a ≠ b → ∃ i : Fin 2, alt a i = b := by decide
        obtain ⟨i, hi⟩ := hAlt (color v) c he
        let f : Option (Option (Fin n)) → Vertex (Hubs n) (Groups n) (Leaves n)
          | none => hub (.inl (v, c))
          | some none => group (.inl (v, i))
          | some (some j) => leaf (.inl (v, i, j))
        have hf : Function.Injective f := by
          rintro (_ | (_ | a)) (_ | (_ | b)) h <;>
            simp_all [f, hub, group, leaf]
        have h := card_fiber (root place assign) (Sum.inl (v, c)) f hf (by
          rintro (_ | (_ | j))
          · rfl
          · simp [f, root, group, assign, hi]
          · simp [f, root, leaf, place, assign, hi])
        simpa only [Finite.card_option, Nat.card_fin] using h
    · have hz : z = 0 := Subsingleton.elim _ _
      subst z
      let f : Option (Fin (n + 1)) → Vertex (Hubs n) (Groups n) (Leaves n) :=
        fun o => o.elim (hub trash) (fun j => leaf (.inr j))
      have hf : Function.Injective f := by
        intro a b h
        cases a <;> cases b <;> simp_all [f, hub, leaf]
      have h := card_fiber (root place assign) trash f hf (by
        intro o
        cases o <;> rfl)
      simpa only [Finite.card_option, Nat.card_fin] using h

-- Number the four kinds of edges by nested scans over unary indices and write
-- their endpoint numbers in binary.
private def tripleLabel (m n k : ℕ) : Fin m × Fin n × Fin k ≃ Fin (m * (n * k)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

private abbrev hubCount (n : ℕ) := n * 3 + 1

private abbrev groupCount (n : ℕ) := n * 2 + n * ((n + 1) * 3)

private abbrev bundleLeafCount (n : ℕ) := n * (2 * n)

private abbrev vertexCount (n : ℕ) :=
  hubCount n + (groupCount n + (bundleLeafCount n + (n + 1)))

private def labeling (n : ℕ) : Vertex (Hubs n) (Groups n) (Leaves n) ≃ Fin (vertexCount n) :=
  (Equiv.sumCongr ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)
    ((Equiv.sumCongr
      ((Equiv.sumCongr finProdFinEquiv (tripleLabel n (n + 1) 3)).trans finSumFinEquiv)
      ((Equiv.sumCongr (tripleLabel n 2 n) (Equiv.refl _)).trans finSumFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

private abbrev treeInstance (n : ℕ) (adj : ℕ → ℕ → Bool) : BoundedDiameterSpanningTreeInstance :=
  (vertexCount n, (links (groups n) (leaves n) place (choices adj)).map (encodeEdge (labeling n)),
    n + 2, groupCount n)

private theorem card_groups (n : ℕ) : Fintype.card (Groups n) = groupCount n := by
  simp [groupCount]

private theorem tree_correct {n : ℕ} {adj : ℕ → ℕ → Bool} (hn : 0 < n)
    (hs : ∀ u v, adj u v = adj v u)
    (hl : ∀ v : Fin n, adj v.val v.val = false) :
    kCapacitatedTreePartitionDec (bitEncode (treeInstance n adj)) = true ↔
      ∃ color : Fin n → Fin 3, ∀ u v : Fin n, adj u.val v.val = true → color u ≠ color v := by
  have hw : WellFormed (treeInstance n adj) :=
    links_wellFormed (labeling n) (nodup_groups n) (nodup_leaves n) (nodup_choices adj)
      (by omega) (by positivity)
  simp only [kCapacitatedTreePartitionDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  unfold treeInstance
  rw [← card_groups n]
  constructor
  · intro hf
    obtain ⟨assign, ha, hc⟩ := assignment_of_feasible (labeling n) card_region_small hf
    exact color_of_assignment hs hl assign ha hc
  · rintro ⟨c, hc⟩
    obtain ⟨assign, ha, ht⟩ := assignment_of_color hs c hc
    exact feasible_of_assignment (labeling n) (nodup_groups n) mem_groups mem_leaves assign ha ht

open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open CardinalitySubsetSum (polyFramedLength)
open GraphColoring.Transducer (convF isPolyTime_convF)
open GraphColoring.Hardness (convF_encodeE gad gad_good)

private abbrev Bits := List Bool

private def pairTest (c e : Bits) : Bool :=
  (decide (decodeNat (firstFrame c) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame c) = decodeNat (afterFrame e))) ||
  (decide (decodeNat (firstFrame c) = decodeNat (afterFrame e)) &&
    decide (decodeNat (afterFrame c) = decodeNat (firstFrame e)))

private theorem poly_pairTest : IsPolyTime (fun s => pairTest (firstFrame s) (afterFrame s)) := by
  have h₁ := polyFirstFrame.comp polyFirstFrame
  have h₂ := polyFirstFrame.comp polyAfterFrame
  have h₃ := polyAfterFrame.comp polyFirstFrame
  have h₄ := polyAfterFrame.comp polyAfterFrame
  exact IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.and (polyNatEq h₁ h₃) (polyNatEq h₂ h₄))
    (IsPolyTime.combine Bool.and (polyNatEq h₁ h₄) (polyNatEq h₂ h₃))

private def adjacent (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  decide ((u, v) ∈ es ∨ (v, u) ∈ es)

private theorem adjacent_symm (es : List (ℕ × ℕ)) (u v : ℕ) :
    adjacent es u v = adjacent es v u := by
  simp only [adjacent, decide_eq_decide]
  exact or_comm

private def lookup (edges : Bits) (u v : ℕ) : Bool :=
  anyF pairTest (delimit (encodeNat u) ++ encodeNat v) edges

private theorem lookup_spec (es : List (ℕ × ℕ)) (u v : ℕ) :
    lookup (bitEncode es) u v = adjacent es u v := by
  have hp (b : Bits) (e : ℕ × ℕ) (he : bitDecode b = some e) :
      pairTest (delimit (encodeNat u) ++ encodeNat v) b =
        decide (e = (u, v) ∨ e = (v, u)) := by
    obtain ⟨a, c⟩ := e
    obtain ⟨ha, hc⟩ := decode_pair_fields he
    change some (decodeNat (firstFrame b)) = some a at ha
    change some (decodeNat (afterFrame b)) = some c at hc
    simp only [Option.some.injEq] at ha hc
    simp [pairTest, ha, hc, Prod.mk.injEq, eq_comm, and_comm]
  rw [lookup, anyF_decode (bitDecode_bitEncode es) hp]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq, adjacent]
  constructor
  · rintro ⟨e, hm, rfl | rfl⟩
    · exact Or.inl hm
    · exact Or.inr hm
  · rintro (hm | hm)
    · exact ⟨_, hm, Or.inl rfl⟩
    · exact ⟨_, hm, Or.inr rfl⟩

@[simp] private theorem decode_nat (n : ℕ) : decodeNat (encodeNat n) = n := by
  have h := bitDecode_bitEncode n
  exact Option.some.inj h

private theorem poly_encode_add {a b : Bits → ℕ}
    (ha : IsPolyTime fun x => encodeNat (a x)) (hb : IsPolyTime fun x => encodeNat (b x)) :
    IsPolyTime fun x => encodeNat (a x + b x) := by
  simpa using polyEncodeAdd ha hb

private theorem poly_encode_mul {a b : Bits → ℕ}
    (ha : IsPolyTime fun x => encodeNat (a x)) (hb : IsPolyTime fun x => encodeNat (b x)) :
    IsPolyTime fun x => encodeNat (a x * b x) := by
  simpa using polyEncodeMul ha hb

private theorem poly_encode_length {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun x => encodeNat (f x).length := by
  have h := (hf.comp polyFramedLength).comp polyFirstFrame
  have he (x : Bits) : firstFrame (delimit (encodeNat (f x).length)) = encodeNat (f x).length := by
    simpa only [List.append_nil] using firstFrame_delimit (encodeNat (f x).length) []
  simpa only [Function.comp_def, he] using h

private theorem poly_nat_lt {a b : Bits → ℕ}
    (ha : IsPolyTime fun x => encodeNat (a x)) (hb : IsPolyTime fun x => encodeNat (b x)) :
    IsPolyTime fun x => decide (a x < b x) := by
  simpa using polyNatLt ha hb

private theorem poly_lookup {es : Bits → Bits} {a b : Bits → ℕ} (hes : IsPolyTime es)
    (ha : IsPolyTime fun x => encodeNat (a x)) (hb : IsPolyTime fun x => encodeNat (b x)) :
    IsPolyTime fun x => lookup (es x) (a x) (b x) :=
  polyAnyF poly_pairTest (polyPack ha hb) hes

private abbrev hubId (v c : ℕ) := c + 3 * v

private abbrev bundleId (n v b : ℕ) := hubCount n + (b + 2 * v)

private abbrev tokenId (n v j c : ℕ) :=
  hubCount n + (n * 2 + ((c + 3 * j) + ((n + 1) * 3) * v))

private abbrev bundleLeafId (n v b j : ℕ) :=
  hubCount n + (groupCount n + ((j + n * b) + (2 * n) * v))

private abbrev trashLeafId (n j : ℕ) :=
  hubCount n + (groupCount n + (bundleLeafCount n + j))

private def item (s t w : ℕ) : Bits := delimit (bitEncode (s, t, w))

private theorem poly_item {s t w : Bits → ℕ}
    (hs : IsPolyTime fun x => encodeNat (s x)) (ht : IsPolyTime fun x => encodeNat (t x))
    (hw : IsPolyTime fun x => encodeNat (w x)) : IsPolyTime fun x => item (s x) (t x) (w x) :=
  (polyPack hs (polyPack ht hw)).comp polyDelimit

private def tab (n : ℕ) (f : ℕ → Bits) : Bits := (List.range n).flatMap f

private theorem poly_tab {n : Bits → ℕ} {f : Bits → ℕ → Bits}
    (hn : IsPolyTime fun x => List.replicate (n x) false)
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => tab (n x) (f x) :=
  polyFlatMapRange hn hf

private def tokenItems (n v j c : ℕ) (a : Bool) : Bits :=
  let src := tokenId n v j c
  item src (n * 3) 1 ++
    if a then
      if j < n ∧ v < j then item src (hubId v c) 1 ++ item src (hubId j c) 1
      else if j < v then [] else item src (hubId v c) 1
    else item src (hubId v c) 1

private def edgeItems (n : ℕ) (adj : ℕ → ℕ → Bool) : Bits :=
  (tab n fun v => tab 2 fun b => tab n fun j => item (bundleLeafId n v b j) (bundleId n v b) 0) ++
  (tab (n + 1) fun j => item (trashLeafId n j) (n * 3) 0) ++
  ((tab n fun v => tab 2 fun b => tab 3 fun c => item (bundleId n v b) (hubId v c) 1) ++
  (tab n fun v => tab (n + 1) fun j => tab 3 fun c => tokenItems n v j c (adj v j)))

private theorem poly_const_nat (n : ℕ) : IsPolyTime (fun _ : Bits => encodeNat n) :=
  polyConst _

private theorem poly_hubCount {n : Bits → ℕ} (hn : IsPolyTime fun x => encodeNat (n x)) :
    IsPolyTime fun x => encodeNat (hubCount (n x)) :=
  poly_encode_add (poly_encode_mul hn (poly_const_nat 3)) (poly_const_nat 1)

private theorem poly_groupCount {n : Bits → ℕ} (hn : IsPolyTime fun x => encodeNat (n x)) :
    IsPolyTime fun x => encodeNat (groupCount (n x)) :=
  poly_encode_add (poly_encode_mul hn (poly_const_nat 2))
    (poly_encode_mul hn
      (poly_encode_mul (poly_encode_add hn (poly_const_nat 1)) (poly_const_nat 3)))

private theorem poly_hubId {v c : Bits → ℕ} (hv : IsPolyTime fun x => encodeNat (v x))
    (hc : IsPolyTime fun x => encodeNat (c x)) :
    IsPolyTime fun x => encodeNat (hubId (v x) (c x)) :=
  poly_encode_add hc (poly_encode_mul (poly_const_nat 3) hv)

private theorem poly_bundleId {n v b : Bits → ℕ} (hn : IsPolyTime fun x => encodeNat (n x))
    (hv : IsPolyTime fun x => encodeNat (v x)) (hb : IsPolyTime fun x => encodeNat (b x)) :
    IsPolyTime fun x => encodeNat (bundleId (n x) (v x) (b x)) :=
  poly_encode_add (poly_hubCount hn) (poly_encode_add hb (poly_encode_mul (poly_const_nat 2) hv))

private theorem tokenItems_poly {n v j c : Bits → ℕ} {a : Bits → Bool}
    (hn : IsPolyTime fun x => encodeNat (n x)) (hv : IsPolyTime fun x => encodeNat (v x))
    (hj : IsPolyTime fun x => encodeNat (j x)) (hc : IsPolyTime fun x => encodeNat (c x))
    (ha : IsPolyTime a) : IsPolyTime fun x => tokenItems (n x) (v x) (j x) (c x) (a x) := by
  have hs : IsPolyTime fun x => encodeNat (tokenId (n x) (v x) (j x) (c x)) :=
    poly_encode_add (poly_hubCount hn) (poly_encode_add (poly_encode_mul hn (poly_const_nat 2))
      (poly_encode_add (poly_hubId hj hc)
        (poly_encode_mul (poly_encode_mul (poly_encode_add hn (poly_const_nat 1))
          (poly_const_nat 3)) hv)))
  have h₁ := poly_item hs (poly_encode_mul hn (poly_const_nat 3)) (poly_const_nat 1)
  have hv' := poly_item hs (poly_hubId hv hc) (poly_const_nat 1)
  have hj' := poly_item hs (poly_hubId hj hc) (poly_const_nat 1)
  have hAnd (p q : Prop) [Decidable p] [Decidable q] :
      (decide p && decide q) = decide (p ∧ q) := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have hb : IsPolyTime (fun x => decide (j x < n x ∧ v x < j x)) := by
    simpa only [hAnd] using
      IsPolyTime.combine Bool.and (poly_nat_lt hj hn) (poly_nat_lt hv hj)
  have h := polyAppend h₁ (polyIte ha
    (polyIte hb (polyAppend hv' hj') (polyIte (poly_nat_lt hj hv) (polyConst []) hv')) hv')
  simpa only [tokenItems, decide_eq_true_eq] using h

private theorem poly_unary_length {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun x => List.replicate (f x).length false := by
  simpa only [Function.comp_def, Polynomial.eval_X] using hf.comp (polySize Polynomial.X)

private theorem poly_unary_succ {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun x => List.replicate ((f x).length + 1) false := by
  simpa only [List.replicate_succ, List.singleton_append] using
    polyAppend (polyConst [false]) (poly_unary_length hf)

private def emit (s : Bits) : Bits :=
  let n := (firstFrame s).length
  delimit (encodeNat (vertexCount n)) ++
    (delimit (edgeItems n (lookup (afterFrame s))) ++
      (delimit (encodeNat (n + 2)) ++ encodeNat (groupCount n)))

private theorem poly_edgeItems :
    IsPolyTime fun s => edgeItems (firstFrame s).length (lookup (afterFrame s)) := by
  unfold edgeItems
  apply polyAppend
  · apply polyAppend
    · apply poly_tab (poly_unary_length polyFirstFrame)
      apply poly_tab (polyConst (List.replicate 2 false))
      have hdim := polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)
      apply poly_tab (poly_unary_length hdim)
      have hn := poly_encode_length (polyAfterFrame.comp hdim)
      have hv := poly_encode_length (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame))
      have hb := poly_encode_length (polyAfterFrame.comp polyFirstFrame)
      have hj := poly_encode_length polyFirstFrame
      have hs := poly_encode_add (poly_hubCount hn) (poly_encode_add (poly_groupCount hn)
        (poly_encode_add (poly_encode_add hj (poly_encode_mul hn hb))
          (poly_encode_mul (poly_encode_mul (poly_const_nat 2) hn) hv)))
      exact poly_item hs (poly_bundleId hn hv hb) (poly_const_nat 0)
    · apply poly_tab (poly_unary_succ polyFirstFrame)
      have hn := poly_encode_length (polyAfterFrame.comp polyFirstFrame)
      have hs := poly_encode_add (poly_hubCount hn) (poly_encode_add (poly_groupCount hn)
        (poly_encode_add (poly_encode_mul hn (poly_encode_mul (poly_const_nat 2) hn))
          (poly_encode_length polyFirstFrame)))
      exact poly_item hs (poly_encode_mul hn (poly_const_nat 3)) (poly_const_nat 0)
  · apply polyAppend
    · apply poly_tab (poly_unary_length polyFirstFrame)
      apply poly_tab (polyConst (List.replicate 2 false))
      apply poly_tab (polyConst (List.replicate 3 false))
      have hn := poly_encode_length (polyAfterFrame.comp
        (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)))
      have hv := poly_encode_length (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame))
      have hb := poly_encode_length (polyAfterFrame.comp polyFirstFrame)
      exact poly_item (poly_bundleId hn hv hb) (poly_hubId hv (poly_encode_length polyFirstFrame))
        (poly_const_nat 1)
    · apply poly_tab (poly_unary_length polyFirstFrame)
      apply poly_tab (poly_unary_succ (polyAfterFrame.comp polyFirstFrame))
      apply poly_tab (polyConst (List.replicate 3 false))
      have hn := poly_encode_length (polyAfterFrame.comp
        (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)))
      have hv := poly_encode_length (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame))
      have hj := poly_encode_length (polyAfterFrame.comp polyFirstFrame)
      have he := polyAfterFrame.comp
        (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame))
      exact tokenItems_poly hn hv hj (poly_encode_length polyFirstFrame) (poly_lookup he hv hj)

private theorem poly_emit : IsPolyTime emit := by
  have hn := poly_encode_length polyFirstFrame
  have hm := poly_encode_add (poly_hubCount hn) (poly_encode_add (poly_groupCount hn)
    (poly_encode_add (poly_encode_mul hn (poly_encode_mul (poly_const_nat 2) hn))
      (poly_encode_add hn (poly_const_nat 1))))
  exact polyPack hm (polyPack poly_edgeItems
    (polyPack (poly_encode_add hn (poly_const_nat 2)) (poly_groupCount hn)))

private theorem tab_fin (n : ℕ) (f : ℕ → Bits) :
    tab n f = (List.finRange n).flatMap (fun i => f i.val) := by
  simp only [tab, ← List.map_coe_finRange_eq_range, List.flatMap_map]

private theorem linkItems (n : ℕ) (adj : ℕ → ℕ → Bool) :
    edgeItems n adj =
      bitEncode ((links (groups n) (leaves n) place (choices adj)).map
        (encodeEdge (labeling n))) := by
  have htoken (v : Fin n) (j : Fin (n + 1)) (c : Fin 3) :
      tokenItems n v.val j.val c.val (adj v.val j.val) =
        (choices adj (.inr (v, j, c))).flatMap fun h =>
          delimit (bitEncode (encodeEdge (labeling n) (group (.inr (v, j, c)), hub h, 1))) := by
    have hItem (i : Fin n) :
        item (tokenId n v.val j.val c.val) (hubId i.val c.val) 1 =
          delimit (bitEncode (encodeEdge (labeling n)
            (group (.inr (v, j, c)), hub (.inl (i, c)), 1))) :=
      rfl
    unfold tokenItems choices
    simp only [List.flatMap_cons]
    congr 1
    by_cases ha : adj v.val j.val = true
    · by_cases hj : j.val < n ∧ v.val < j.val
      · simp only [ha, ite_true, ite_eq_left hj, dite_eq_left hj, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, hItem]
        rfl
      · by_cases hl : j.val < v.val <;>
          simp only [ha, ite_true, ite_eq_right hj, dite_eq_right hj, hl, ite_true, ite_false,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, hItem]
    · simp only [ite_eq_right ha, List.flatMap_cons, List.flatMap_nil, List.append_nil, hItem]
  change _ = ((((links (groups n) (leaves n) place (choices adj)).map
    (encodeEdge (labeling n))).map bitEncode).map delimit).flatten
  simp only [List.flatten_eq_flatMap, List.flatMap_map, id_eq]
  simp only [List.map_map, List.flatMap_map, Function.comp_def, links, leaves, groups,
    List.map_append, List.flatMap_append, List.flatMap_assoc, pairs, triples, edgeItems, tab_fin]
  simp only [List.append_assoc]
  apply congrArg₂ List.append
  · rfl
  · apply congrArg₂ List.append
    · rfl
    · apply congrArg₂ List.append
      · rfl
      · apply List.flatMap_congr
        intro v _
        apply List.flatMap_congr
        intro j _
        apply List.flatMap_congr
        intro c _
        exact htoken v j c

private theorem emit_spec (es : List (ℕ × ℕ)) (n : ℕ) :
    emit (delimit (List.replicate n false) ++ bitEncode es) =
      bitEncode (treeInstance n (adjacent es)) := by
  have hl : lookup (bitEncode es) = adjacent es := funext fun u => funext (lookup_spec es u)
  simp only [emit, firstFrame_delimit, afterFrame_delimit, List.length_replicate, hl, linkItems]
  rfl

private def prepare (x : Bits) : Bits :=
  delimit (List.replicate (3 * x.length + 1) false) ++
    firstFrame (afterFrame (convF x))

private theorem poly_prepare : IsPolyTime prepare := by
  have h := polySize (Polynomial.C 3 * Polynomial.X + 1)
  have h' : IsPolyTime (fun x : Bits => List.replicate (3 * x.length + 1) false) := by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one] using h
  exact polyPack h' ((isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame)

private theorem padded_proper {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∃ color : Fin n → Fin 3,
      ∀ u v : Fin n, adjacent es u.val v.val = true → color u ≠ color v) ↔
    ∃ color, ColProper color es := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun v => if hv : v < n then c ⟨v, hv⟩ else 0, ?_⟩
    rintro ⟨u, v⟩ he
    obtain ⟨hu, hv⟩ := hb _ he
    simp only [hu, hv, dite_true]
    exact hc ⟨u, hu⟩ ⟨v, hv⟩ (decide_eq_true (Or.inl he))
  · rintro ⟨c, hc⟩
    refine ⟨fun v => c v.val, fun u v he => ?_⟩
    rcases of_decide_eq_true he with he' | he'
    · exact hc _ he'
    · exact (hc _ he').symm

private theorem reduction_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = kCapacitatedTreePartitionDec (emit (prepare (encodeE n es))) := by
  let m := 3 * (encodeE n es).length + 1
  have hpos : 0 < m := by omega
  have hlen : es.length ≤ (edgeBits es).length := by
    clear hb
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  have hbound : n + 3 * es.length ≤ m := by
    unfold m
    rw [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  obtain ⟨-, hg⟩ := gad_good n es n le_rfl (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩)
  have hgad : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hg e he).2.1, (hg e he).2.2.1, (hg e he).2.2.2.1⟩
  have hloop (v : Fin m) : adjacent (gad n es) v.val v.val = false := by
    simp only [adjacent, or_self, decide_eq_false_iff_not]
    exact fun he => (hgad _ he).2.2 rfl
  have hprep : prepare (encodeE n es) = delimit (List.replicate m false) ++
      bitEncode (gad n es) := by
    rw [prepare, convF_encodeE]
    change delimit (List.replicate m false) ++
      firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
        (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)))) = _
    simp only [afterFrame_delimit, firstFrame_delimit]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, hprep, emit_spec, tree_correct hpos (adjacent_symm _) hloop,
    padded_proper (fun e he => ⟨(hgad e he).1.trans_le hbound, (hgad e he).2.1.trans_le hbound⟩),
    ← colorable_iff_exists_colProper hgad]
  refine ⟨fun h => (GraphColoring.Hardness.colorable_target_iff hb).mpr h.2, fun h =>
    ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩,
      (GraphColoring.Hardness.colorable_target_iff hb).mp h⟩⟩

end Helpers

open Cslib.Complexity.Karp

/-- **SAT reduces to k-CAPACITATED TREE PARTITION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM K-CAPACITATED TREE PARTITION;
Imielińska, Kalantari and Khachiyan (1993), as recorded by Goemans and Williamson (1995). -/
public theorem satDec_polyManyOneRed_kCapacitatedTreePartition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kCapacitatedTreePartitionDec := by
  refine ⟨emit ∘ prepare ∘ reduceCol, ?_, fun x => ?_⟩
  · exact isPolyTime_reduceCol.comp (poly_prepare.comp poly_emit)
  simp only [Function.comp_apply]
  rw [satDec_eq_col3Dec_reduceCol]
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [hx]
  exact reduction_correct hb

end MetaMathlibExt.Complexity.NPComplete.KCapacitatedTreePartition
