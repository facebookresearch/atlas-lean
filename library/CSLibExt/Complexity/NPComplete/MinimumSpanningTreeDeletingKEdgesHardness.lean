/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumKCutHardness
import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# SAT reduces to MINIMUM SPANNING TREE DELETING K EDGES

The reduction preserves the decision on every bit string.

Source:
G. N. Frederickson and R. Solis-Oba, "Increasing the weight of minimum spanning trees",
Journal of Algorithms 33 (1999), 244-266, doi:10.1006/jagm.1999.1026 (the version in which
edge weights are fixed and edges are removed at unit cost is NP-hard);
W. Liang, "Finding the k most vital edges with respect to minimum spanning trees for fixed k",
Discrete Applied Mathematics 113 (2001), 319-327, doi:10.1016/S0166-218X(01)00189-5
(Section 1 states the problem with `|S*| = k` and records that Frederickson and Solis-Oba proved
it NP-complete);
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem
MAXIMUM MINIMUM SPANNING TREE DELETING K
EDGES.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdges

open SimpleGraph

private theorem adj_iff {n : ℕ} {L : Edges} {u v : Fin n} :
    (edgesGraph n L).Adj u v ↔
      u ≠ v ∧ ∃ e ∈ L, ends e = (u.val, v.val) ∨ ends e = (v.val, u.val) := by
  simp only [edgesGraph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, List.mem_map]
  aesop

private def zeroEdges (L : Edges) : Edges := L.filter fun e => e.2.2 == 0

private theorem mem_zeroEdges {L : Edges} {e : Edge} :
    e ∈ zeroEdges L ↔ e ∈ L ∧ e.2.2 = 0 := by simp [zeroEdges]

private theorem weight_add_zeros {L : Edges} (h : ∀ e ∈ L, e.2.2 ≤ 1) :
    weight L + (zeroEdges L).length = L.length := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    have hw := h e List.mem_cons_self
    have hL := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    have hs : e.2.2 = 0 ∨ e.2.2 = 1 := by omega
    rcases hs with hs | hs <;> simp [weight, zeroEdges, hs] at hL ⊢ <;> omega

private noncomputable def selectEdges {n : ℕ} (L : Edges) (G : SimpleGraph (Fin n)) : Edges :=
  open Classical in
  L.filter fun e => decide (∃ hu : e.1 < n, ∃ hv : e.2.1 < n, G.Adj ⟨e.1, hu⟩ ⟨e.2.1, hv⟩)

private theorem mem_selectEdges {n : ℕ} {L : Edges} {G : SimpleGraph (Fin n)} {e : Edge} :
    e ∈ selectEdges L G ↔
      e ∈ L ∧ ∃ hu : e.1 < n, ∃ hv : e.2.1 < n, G.Adj ⟨e.1, hu⟩ ⟨e.2.1, hv⟩ := by
  simp [selectEdges]

private theorem selectEdges_graph {n : ℕ} {L : Edges} {G : SimpleGraph (Fin n)}
    (h : G ≤ edgesGraph n L) : edgesGraph n (selectEdges L G) = G := by
  have oriented {e : Edge} {u v : Fin n} (hp : ends e = (u.val, v.val)) :
      (∃ hu : e.1 < n, ∃ hv : e.2.1 < n, G.Adj ⟨e.1, hu⟩ ⟨e.2.1, hv⟩) ↔ G.Adj u v := by
    obtain ⟨a, b, w⟩ := e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨fun ⟨_, _, ha⟩ => ha, fun ha => ⟨u.isLt, v.isLt, ha⟩⟩
  ext u v
  constructor
  · intro ha
    obtain ⟨_, e, he, hp | hp⟩ := adj_iff.mp ha
    · exact (oriented hp).mp (mem_selectEdges.mp he).2
    · exact ((oriented hp).mp (mem_selectEdges.mp he).2).symm
  · intro ha
    obtain ⟨hne, e, he, hp | hp⟩ := adj_iff.mp (h ha)
    · exact adj_iff.mpr ⟨hne, e, mem_selectEdges.mpr ⟨he, (oriented hp).mpr ha⟩, Or.inl hp⟩
    · exact adj_iff.mpr ⟨hne, e, mem_selectEdges.mpr ⟨he, (oriented hp).mpr ha.symm⟩, Or.inr hp⟩

private theorem tree_weight_components {n : ℕ} {T : Edges} (hs : Simple n T)
    (hw : ∀ e ∈ T, e.2.2 ≤ 1) (ht : (edgesGraph n T).IsTree) :
    weight T + 1 = Nat.card (edgesGraph n (zeroEdges T)).ConnectedComponent := by
  have hz : (zeroEdges T).Sublist T := List.filter_sublist
  have hst := hs.restrict hz.subset (hz.nodup hs.nodup)
  have ha := ht.isAcyclic.anti (graph_mono hz.subset)
  have hc := ha.ncard_edgeSet_add_card_connectedComponent
  rw [graph_card hst, Nat.card_fin] at hc
  have htlen := tree_size hs ht
  have hwt := weight_add_zeros hw
  omega

private theorem tree_weight_lower {n : ℕ} {R T : Edges} (hr : Simple n R)
    (hw : ∀ e ∈ R, e.2.2 ≤ 1) (ht : IsSpanningTree n R T) :
    Nat.card (edgesGraph n (zeroEdges R)).ConnectedComponent ≤ weight T + 1 := by
  have hs := hr.restrict ht.1.subset (ht.1.nodup hr.nodup)
  rw [tree_weight_components hs (fun e he => hw e (ht.1.subset he)) ht.2]
  exact ConnectedComponent.card_le_card_of_le (graph_mono (ht.1.filter _).subset)

private theorem minimum_tree_weight {n : ℕ} {R : Edges} (hs : Simple n R)
    (hw : ∀ e ∈ R, e.2.2 ≤ 1) (hc : (edgesGraph n R).Connected) :
    ∃ T, IsSpanningTree n R T ∧
      weight T + 1 = Nat.card (edgesGraph n (zeroEdges R)).ConnectedComponent ∧
      ∀ U, IsSpanningTree n R U → weight T ≤ weight U := by
  classical
  let Z := edgesGraph n (zeroEdges R)
  let G := edgesGraph n R
  have hZG : Z ≤ G := graph_mono List.filter_sublist.subset
  obtain ⟨F, hFZ, hFa, hreach⟩ := Z.exists_isAcyclic_reachable_eq_le
  obtain ⟨H, hFH, hHG, hH⟩ := hc.exists_isTree_le_of_le_of_isAcyclic (hFZ.trans hZG) hFa
  let T := selectEdges R H
  have hTg := selectEdges_graph hHG
  have hT : IsSpanningTree n R T := ⟨List.filter_sublist, hTg.symm ▸ hH⟩
  have hFle : F ≤ edgesGraph n (zeroEdges T) := by
    rw [← selectEdges_graph hFZ]
    apply graph_mono
    intro e he
    obtain ⟨hz, hu, hv, hf⟩ := mem_selectEdges.mp he
    obtain ⟨hr, he0⟩ := mem_zeroEdges.mp hz
    exact mem_zeroEdges.mpr ⟨mem_selectEdges.mpr ⟨hr, hu, hv, hFH hf⟩, he0⟩
  have hcardF : Nat.card F.ConnectedComponent = Nat.card Z.ConnectedComponent := by
    change Nat.card (Quot F.Reachable) = Nat.card (Quot Z.Reachable)
    rw [hreach]
  have hle := ConnectedComponent.card_le_card_of_le hFle
  rw [hcardF] at hle
  have hR := hs.restrict hT.1.subset (hT.1.nodup hs.nodup)
  rw [← tree_weight_components hR (fun e he => hw e (hT.1.subset he)) hT.2] at hle
  have hmin := tree_weight_lower hs hw hT
  have heq : weight T + 1 = Nat.card Z.ConnectedComponent := le_antisymm hle hmin
  refine ⟨T, hT, heq, fun U hU => ?_⟩
  exact Nat.le_of_succ_le_succ (heq.trans_le (tree_weight_lower hs hw hU))

private def light (es : List (ℕ × ℕ)) : Edges := es.map fun e => (e.1, e.2, 0)

private def spokes (n : ℕ) : Edges := (List.range n).map fun v => (v, n, 1)

private def lifted (n : ℕ) (es : List (ℕ × ℕ)) (k b : ℕ) :
    MinimumSpanningTreeDeletingKEdgesInstance := (n + 1, light es ++ spokes n, b, k)

private theorem lightWeight {es : List (ℕ × ℕ)} {e : Edge} (he : e ∈ light es) : e.2.2 = 0 := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  rfl

private theorem spokeWeight {n : ℕ} {e : Edge} (he : e ∈ spokes n) : e.2.2 = 1 := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  rfl

private theorem lightBounds {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ a ∈ es, a.1 < a.2 ∧ a.2 < n) {e : Edge} (he : e ∈ light es) :
    e.1 < e.2.1 ∧ e.2.1 < n := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  exact hb a ha

private theorem simple_lifted {n : ℕ} {es : List (ℕ × ℕ)} (hn : es.Nodup)
    (hb : ∀ a ∈ es, a.1 < a.2 ∧ a.2 < n) : Simple (n + 1) (light es ++ spokes n) := by
  have hends (e : Edge) (he : e ∈ light es ++ spokes n) :
      e.1 < e.2.1 ∧ e.2.1 ≤ n := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨h₁, h₂⟩ := lightBounds hb he
      exact ⟨h₁, h₂.le⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
      exact ⟨List.mem_range.mp hv, le_rfl⟩
  refine ⟨?_, fun e he => ?_⟩
  · simp only [List.map_append, light, spokes, List.map_map, Function.comp_def, ends, List.map_id']
    refine List.nodup_append.mpr ⟨hn, List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).1), ?_⟩
    intro a ha b hb' hab
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb'
    have hh := (hb a ha).2
    exact hh.ne (congrArg Prod.snd hab)
  · obtain ⟨h₁, h₂⟩ := hends e he
    refine ⟨by omega, by omega, h₁.ne, fun h => ?_⟩
    obtain ⟨e', he', h'⟩ := List.mem_map.mp h
    have hlt := (hends e' he').1
    rw [(Prod.mk.inj h').1, (Prod.mk.inj h').2] at hlt
    exact h₁.not_gt hlt

private theorem connected_with_spokes {n : ℕ} {R : Edges} (h : spokes n ⊆ R) :
    (edgesGraph (n + 1) R).Connected := by
  have reach (v : Fin (n + 1)) : (edgesGraph (n + 1) R).Reachable v (Fin.last n) := by
    by_cases he : v.val = n
    · rw [show v = Fin.last n from Fin.ext he]
    · have hv : v.val < n := by have := v.isLt; omega
      exact (adj_iff.mpr ⟨fun h' => he (congrArg Fin.val h'), (v.val, n, 1),
        h (List.mem_map.mpr ⟨v.val, List.mem_range.mpr hv, rfl⟩), Or.inl rfl⟩).reachable
  have : Nonempty (Fin (n + 1)) := ⟨Fin.last n⟩
  exact ⟨fun u v => (reach u).trans (reach v).symm⟩

private theorem mem_zero_retained {n : ℕ} {es : List (ℕ × ℕ)} {D : Edges} {e : Edge} :
    e ∈ zeroEdges ((light es ++ spokes n).filter fun f => f ∉ D) ↔ e ∈ light es ∧ e ∉ D := by
  simp only [mem_zeroEdges, List.mem_filter, List.mem_append, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨he | he, hD⟩, hz⟩
    · exact ⟨he, hD⟩
    · have h := spokeWeight he
      omega
  · exact fun ⟨he, hD⟩ => ⟨⟨Or.inl he, hD⟩, lightWeight he⟩

private theorem cut_count (es : List (ℕ × ℕ)) (p : ℕ → ℕ) :
    MinimumKCut.cutWeight (MinimumKCut.unitEdges es) p =
      ((light es).filter fun e => p e.1 ≠ p e.2.1).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : p e.1 = p e.2 <;>
      simp [MinimumKCut.cutWeight, MinimumKCut.unitEdges, light, h] at ih ⊢ <;> omega

private theorem extend_deletions {A L : Edges} (h : A.Sublist L) {b : ℕ}
    (ha : A.length ≤ b) (hb : b ≤ L.length) :
    ∃ D, A.Sublist D ∧ D.Sublist L ∧ D.length = b := by
  induction h generalizing b with
  | slnil =>
    have : b = 0 := by simpa using hb
    exact ⟨[], .slnil, .slnil, this.symm⟩
  | @cons A L a h ih =>
    by_cases hle : b ≤ L.length
    · obtain ⟨D, hAD, hDL, hD⟩ := ih ha hle
      exact ⟨D, hAD, hDL.cons a, hD⟩
    · exact ⟨a :: L, h.cons a, .refl _, by simp at hb ⊢; omega⟩
  | @cons_cons A L a h ih =>
    simp only [List.length_cons] at ha hb
    obtain ⟨D, hAD, hDL, hD⟩ := ih (b := b - 1) (by omega) (by omega)
    exact ⟨a :: D, hAD.cons_cons a, hDL.cons_cons a, by simp; omega⟩

private theorem card_ge_of_colours {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {p : V → Fin k} (hon : Function.Surjective p) (h : ∀ {u v}, G.Adj u v → p u = p v) :
    k ≤ Nat.card G.ConnectedComponent := by
  have walk {u v : V} (w : G.Walk u v) : p u = p v := by
    induction w with
    | nil => rfl
    | cons huv _ ih => exact (h huv).trans ih
  let f := ConnectedComponent.lift p (G := G) (fun _ _ w _ => walk w)
  have hf : Function.Surjective f := fun c => by
    obtain ⟨v, rfl⟩ := hon c
    exact ⟨G.connectedComponentMk v, rfl⟩
  simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective f hf

private theorem exists_colours {n k : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (hh : ∀ v, ¬ G.Adj (Fin.last n) v) (hk : 0 < k)
    (h : k + 1 ≤ Nat.card G.ConnectedComponent) :
    ∃ p : Fin n → Fin k, Function.Surjective p ∧
      ∀ {u v : Fin n}, G.Adj u.castSucc v.castSucc → p u = p v := by
  classical
  let c := G.connectedComponentMk (Fin.last n)
  let C := {a : G.ConnectedComponent // a ≠ c}
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hC : k ≤ Fintype.card C := by
    rw [Nat.card_eq_fintype_card] at h
    have hc := Fintype.card_subtype_compl (· = c)
    rw [Fintype.card_subtype_eq] at hc
    change Fintype.card C = Fintype.card G.ConnectedComponent - 1 at hc
    omega
  have rep (u : Fin n) : G.connectedComponentMk u.castSucc ≠ c := fun he => by
    have reach_eq {v : Fin (n + 1)} (hr : G.Reachable (Fin.last n) v) : v = Fin.last n := by
      obtain ⟨w⟩ := hr
      cases w with
      | nil => rfl
      | cons ha _ => exact (hh _ ha).elim
    exact u.isLt.ne (congrArg Fin.val (reach_eq (ConnectedComponent.exact he.symm)))
  let q (v : Fin n) : C := ⟨G.connectedComponentMk v.castSucc, rep v⟩
  have hq : Function.Surjective q := by
    intro a
    obtain ⟨v, hv⟩ := a.val.exists_rep
    have hne : v.val ≠ n := fun hn => a.property
      (hv.symm.trans (congrArg G.connectedComponentMk (Fin.ext hn)))
    have hvlt : v.val < n := by have := v.isLt; omega
    exact ⟨⟨v.val, hvlt⟩, Subtype.ext hv⟩
  have : NeZero k := ⟨hk.ne'⟩
  let i : Fin k → C := fun u => (Fintype.equivFin C).symm (Fin.castLE hC u)
  have hi : Function.Injective i :=
    (Fintype.equivFin C).symm.injective.comp (Fin.castLE_injective hC)
  refine ⟨Function.invFun i ∘ q, (Function.invFun_surjective hi).comp hq, fun ha => ?_⟩
  exact congrArg (Function.invFun i) (Subtype.ext (ConnectedComponent.sound ha.reachable))

private theorem unit_wellFormed {n k b : ℕ} {es : List (ℕ × ℕ)} (hn : es.Nodup)
    (hb : ∀ a ∈ es, a.1 < a.2 ∧ a.2 < n) :
    MinimumKCut.WellFormed (n, MinimumKCut.unitEdges es, k, b) ↔ 2 ≤ k ∧ k ≤ n := by
  constructor
  · exact fun h => h.2.2
  · intro hk
    refine ⟨by simpa [MinimumKCut.unitEdges, List.map_map, Function.comp_def] using hn,
      ?_, hk⟩
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨h₁, h₂⟩ := hb e he
    refine ⟨h₁.trans h₂, h₂, h₁.ne, fun a ha h => ?_⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
    have hf' := (hb f hf).1
    change (f.1, f.2) = (e.2, e.1) at h
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] at hf'
    exact h₁.not_gt hf'

private theorem feasible_lifted {n k b : ℕ} {es : List (ℕ × ℕ)} (hn : es.Nodup)
    (hb : ∀ a ∈ es, a.1 < a.2 ∧ a.2 < n) (hk : 0 < k) (hbudget : b ≤ es.length) :
    MinimumKCut.MinimumKCutFeasible (n, MinimumKCut.unitEdges es, k, b) ↔
      MinimumSpanningTreeDeletingKEdgesFeasible (lifted n es k b) := by
  let L := light es ++ spokes n
  let R (D : Edges) := L.filter (· ∉ D)
  let Z (D : Edges) := edgesGraph (n + 1) (zeroEdges (R D))
  have hr (D) : Simple (n + 1) (R D) := (simple_lifted hn hb).restrict
    List.filter_sublist.subset ((simple_lifted hn hb).nodup.filter _)
  have hw (D) (e) (he : e ∈ R D) : e.2.2 ≤ 1 := by
    rcases List.mem_append.mp (List.mem_filter.mp he).1 with h | h
    · simp [lightWeight h]
    · simp [spokeWeight h]
  constructor
  · rintro ⟨p, hp, hon, hcut⟩
    let A := (light es).filter fun e => p e.1 ≠ p e.2.1
    change MinimumKCut.cutWeight (MinimumKCut.unitEdges es) p ≤ b at hcut
    rw [cut_count] at hcut
    obtain ⟨D, hAD, hDl, hD⟩ := extend_deletions (A := A) List.filter_sublist hcut
      (by simpa [light] using hbudget)
    have hsp : spokes n ⊆ R D := by
      intro e he
      exact List.mem_filter.mpr ⟨List.mem_append_right _ he, by
        apply decide_eq_true
        intro h
        have hz := lightWeight (hDl.subset h)
        have ho := spokeWeight he
        omega⟩
    obtain ⟨T, hT, htw, hm⟩ := minimum_tree_weight (hr D) (hw D) (connected_with_spokes hsp)
    let label (v : Fin (n + 1)) : Fin (k + 1) :=
      if h : v.val < n then Fin.castSucc ⟨p v.val, hp v.val h⟩ else Fin.last k
    have hon' : Function.Surjective label := by
      intro c
      by_cases hc : c.val < k
      · obtain ⟨v, hv, he⟩ := hon c.val hc
        exact ⟨⟨v, hv.trans (Nat.lt_succ_self n)⟩, Fin.ext (by simp [label, hv, he])⟩
      · have hce : c = Fin.last k := Fin.ext (by
          simp only [Fin.val_last]
          have := c.isLt
          omega)
        exact ⟨Fin.last n, by simp [label, hce]⟩
    have hsame {u v} (ha : (Z D).Adj u v) : label u = label v := by
      obtain ⟨_, e, he, heq | heq⟩ := adj_iff.mp ha
      all_goals
        obtain ⟨hel, hnot⟩ := mem_zero_retained.mp he
        have h₁ := lightBounds hb hel
        have h₂ : p e.1 = p e.2.1 := by
          by_contra hne
          exact hnot (hAD.subset (List.mem_filter.mpr ⟨hel, decide_eq_true hne⟩))
        obtain ⟨he₁, he₂⟩ := Prod.mk.inj heq
        exact Fin.ext (by simp [label, ← he₁, ← he₂, h₁.1.trans h₁.2, h₁.2, h₂])
    have hC := card_ge_of_colours hon' hsame
    refine ⟨D, hDl.trans (List.sublist_append_left ..), hD, T, hT, hm, ?_⟩
    change k ≤ weight T
    change weight T + 1 = Nat.card (Z D).ConnectedComponent at htw
    omega
  · rintro ⟨D, hD, hlen, T, hT, hmin, hth⟩
    change D.length = b at hlen
    change IsSpanningTree (n + 1) (R D) T at hT
    change k ≤ weight T at hth
    have hc := hT.2.connected.mono (graph_mono hT.1.subset)
    obtain ⟨U, hU, hUw, _⟩ := minimum_tree_weight (hr D) (hw D) hc
    have hTW := hmin U hU
    have hC : k + 1 ≤ Nat.card (Z D).ConnectedComponent := by
      change weight U + 1 = Nat.card (Z D).ConnectedComponent at hUw
      omega
    have hHub (v : Fin (n + 1)) : ¬ (Z D).Adj (Fin.last n) v := by
      intro ha
      obtain ⟨_, e, he, hh | hh⟩ := adj_iff.mp ha
      all_goals
        have hb' := lightBounds hb (mem_zero_retained.mp he).1
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj hh
        simp only [Fin.val_last] at h₁ h₂
        omega
    obtain ⟨p, hon, hp⟩ := exists_colours hHub hk hC
    let part (v : ℕ) := if h : v < n then (p ⟨v, h⟩).val else 0
    refine ⟨part, fun v hv => by simp [part, hv], ?_, ?_⟩
    · intro c hc
      obtain ⟨v, hv⟩ := hon ⟨c, hc⟩
      exact ⟨v.val, v.isLt, by simp [part, v.isLt, hv]⟩
    · change MinimumKCut.cutWeight (MinimumKCut.unitEdges es) part ≤ b
      rw [cut_count]
      let A := (light es).filter fun e => part e.1 ≠ part e.2.1
      have hsub : A ⊆ D := by
        intro e he
        obtain ⟨hel, hne⟩ := List.mem_filter.mp he
        by_contra hnD
        obtain ⟨h₁, h₂⟩ := lightBounds hb hel
        let u : Fin n := ⟨e.1, h₁.trans h₂⟩
        let v : Fin n := ⟨e.2.1, h₂⟩
        have ha : (Z D).Adj u.castSucc v.castSucc := adj_iff.mpr
          ⟨fun h => h₁.ne (congrArg Fin.val h), e, mem_zero_retained.mpr ⟨hel, hnD⟩, Or.inl rfl⟩
        exact (of_decide_eq_true hne) (by simp [part, u, v, h₁.trans h₂, h₂, ← hp ha])
      have hL := (simple_lifted hn hb).nodup
      have hAn : A.Nodup := (hL.sublist (List.sublist_append_left ..)).filter _
      have hDn := hL.sublist hD
      rw [← hlen, ← List.toFinset_card_of_nodup hAn, ← List.toFinset_card_of_nodup hDn]
      exact Finset.card_le_card fun e he =>
        List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp he))

/-! ### Binary encoding -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open Cslib.Complexity.PolynomialEncoding (PolyCount polyFlatMapRange)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.StreamScan

private theorem edge_encode (u v w : ℕ) : bitEncode ((u, v, w) : Edge) =
    delimit (encodeNat u) ++ (delimit (encodeNat v) ++ encodeNat w) := rfl

private def delay (prev : Option Bool) (b : Bool) : Option Bool × Bits := (some b, prev.toList)

-- The last bit of a unit-weight edge's frame is the whole weight payload.
private def lightBits : Bits → Bits := frameMap delay (fun _ => []) none

private theorem lightBits_encode (es : List (ℕ × ℕ)) :
    lightBits (bitEncode (MinimumKCut.unitEdges es)) = bitEncode (light es) := by
  have drop (p : Bits) (q : Option Bool) : scan delay (fun _ => []) q (p ++ [true]) =
      q.toList ++ p := by
    induction p generalizing q with
    | nil => simp [scan, delay]
    | cons b p ih => simp [scan, delay, ih]
  change frameMap delay (fun _ => []) none
    (((MinimumKCut.unitEdges es).map bitEncode).map delimit).flatten =
      (((light es).map bitEncode).map delimit).flatten
  rw [frameMap_frames]
  simp only [MinimumKCut.unitEdges, light, List.map_map]
  congr 2
  funext ⟨u, v⟩
  simp only [Function.comp_apply, edge_encode, show encodeNat 1 = [true] by decide,
    show encodeNat 0 = [] by decide]
  rw [← List.append_assoc, drop, List.append_nil]
  rfl

private def spokeBits (c : Bits) (i : ℕ) : Bits :=
  let n := firstFrame (afterFrame c)
  if i < decodeNat n then delimit (delimit (encodeNat i) ++ (delimit n ++ encodeNat 1)) else []

private def spokesBits (c : Bits) : Bits :=
  (List.range ((firstFrame c).length + 2)).flatMap (spokeBits c)

private theorem polySpokesBits : IsPolyTime spokesBits := by
  have hm : PolyCount (fun c => (firstFrame c).length + 2) :=
    (PolyCount.length polyFirstFrame).add (PolyCount.const 2)
  have hi := (PolyCount.length polyFirstFrame).binary
  have hn := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  refine polyFlatMapRange hm (f := spokeBits) ?_
  have hp : IsPolyTime (fun s => if decide (decodeNat (encodeNat (firstFrame s).length) <
      decodeNat (firstFrame (afterFrame (afterFrame s)))) then
        delimit (delimit (encodeNat (firstFrame s).length) ++
          (delimit (firstFrame (afterFrame (afterFrame s))) ++ encodeNat 1)) else []) :=
    polyIte (polyNatLt hi hn)
      ((polyPack hi (polyPack hn (polyConst (encodeNat 1)))).comp polyDelimit) (polyConst [])
  simpa only [spokeBits, decode_encodeNat, decide_eq_true_eq] using hp

private theorem spokesBits_encode {x : Bits} {n : ℕ} {es : Edges} {k b : ℕ}
    (h : n ≤ x.length + 2) :
    spokesBits (delimit x ++ bitEncode ((n, es, k, b) : MinimumKCut.MinimumKCutInstance)) =
      bitEncode (spokes n) := by
  have hn : firstFrame (bitEncode ((n, es, k, b) : MinimumKCut.MinimumKCutInstance)) =
      encodeNat n := firstFrame_delimit _ _
  let emit (i : ℕ) := delimit (bitEncode ((i, n, 1) : Edge))
  have hblock (i : ℕ) : spokeBits
      (delimit x ++ bitEncode ((n, es, k, b) : MinimumKCut.MinimumKCutInstance)) i =
        if i < n then emit i else [] := by
    simp only [spokeBits, afterFrame_delimit, hn, decode_encodeNat, emit, edge_encode]
  simp only [spokesBits, firstFrame_delimit]
  rw [funext hblock]
  have trunc (m : ℕ) (hm : n ≤ m) :
      (List.range m).flatMap (fun i => if i < n then emit i else []) =
        (List.range n).flatMap (fun i => if i < n then emit i else []) := by
    induction m with
    | zero =>
      have hn' : n = 0 := by omega
      rw [hn']
    | succ m ih =>
      by_cases he : n ≤ m
      · rw [List.range_succ, List.flatMap_append, ih he]
        simp [Nat.not_lt.mpr he]
      · have hn : n = m + 1 := by omega
        rw [hn]
  rw [trunc _ h]
  have hbits : bitEncode (spokes n) = (List.range n).flatMap emit := by
    change (List.map delimit (List.map bitEncode
      ((List.range n).map fun i => ((i, n, 1) : Edge)))).flatten = _
    generalize List.range n = l
    induction l with
    | nil => rfl
    | cons v l ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih, emit]
  rw [hbits]
  apply List.flatMap_congr
  intro i hi
  simp [List.mem_range.mp hi]

private def liftBits (c : Bits) : Bits :=
  let y := afterFrame c
  let n := firstFrame y
  let es := firstFrame (afterFrame y)
  let k := firstFrame (afterFrame (afterFrame y))
  let b := afterFrame (afterFrame (afterFrame y))
  if decodeNat k < 2 then [] else
  if decodeNat n < decodeNat k then [] else
    delimit (encodeNat (decodeNat n + 1)) ++
      (delimit (lightBits es ++ spokesBits c) ++ (delimit b ++ k))

private theorem polyLiftBits : IsPolyTime liftBits := by
  have hn := polyAfterFrame.comp polyFirstFrame
  have htail := polyAfterFrame.comp polyAfterFrame
  have he := htail.comp polyFirstFrame
  have htail' := htail.comp polyAfterFrame
  have hk := htail'.comp polyFirstFrame
  have hb := htail'.comp polyAfterFrame
  have hp := polyIte (polyNatLt hk (polyConst (encodeNat 2))) (polyConst [])
    (polyIte (polyNatLt hn hk) (polyConst [])
      (polyPack (polyEncodeAdd hn (polyConst (encodeNat 1)))
        (polyPack (polyAppend (he.comp (polyFrameMap delay (fun _ => []) none)) polySpokesBits)
          (polyPack hb hk))))
  unfold liftBits
  simpa only [lightBits, Function.comp_apply, decode_encodeNat, decide_eq_true_eq] using hp

private theorem liftBits_encode (x : Bits) (n : ℕ) (es : List (ℕ × ℕ)) (k b : ℕ)
    (h : n ≤ x.length + 2) :
    liftBits (delimit x ++ bitEncode ((n, MinimumKCut.unitEdges es, k, b) :
      MinimumKCut.MinimumKCutInstance)) =
      if 2 ≤ k ∧ k ≤ n then bitEncode (lifted n es k b) else [] := by
  let y := bitEncode ((n, MinimumKCut.unitEdges es, k, b) : MinimumKCut.MinimumKCutInstance)
  have hy : y = delimit (encodeNat n) ++ (delimit (bitEncode (MinimumKCut.unitEdges es)) ++
      (delimit (encodeNat k) ++ encodeNat b)) := rfl
  have hn : firstFrame y = encodeNat n := by rw [hy, firstFrame_delimit]
  have he : firstFrame (afterFrame y) = bitEncode (MinimumKCut.unitEdges es) := by
    rw [hy, afterFrame_delimit, firstFrame_delimit]
  have hk : firstFrame (afterFrame (afterFrame y)) = encodeNat k := by
    rw [hy, afterFrame_delimit, afterFrame_delimit, firstFrame_delimit]
  have hb : afterFrame (afterFrame (afterFrame y)) = encodeNat b := by
    rw [hy, afterFrame_delimit, afterFrame_delimit, afterFrame_delimit]
  change liftBits (delimit x ++ y) = _
  have hs : spokesBits (delimit x ++ y) = bitEncode (spokes n) := spokesBits_encode h
  simp only [liftBits, afterFrame_delimit, hn, he, hk, hb, decode_encodeNat, lightBits_encode, hs]
  by_cases hk₁ : k < 2
  · simp [hk₁, Nat.not_le.mpr hk₁]
  by_cases hk₂ : n < k
  · simp [hk₂, hk₁, Nat.not_le.mpr hk₂]
  rw [ite_eq_right hk₁, ite_eq_right hk₂,
    ite_eq_left ⟨Nat.le_of_not_gt hk₁, Nat.le_of_not_gt hk₂⟩]
  change _ = delimit (encodeNat (n + 1)) ++
    (delimit (bitEncode (light es ++ spokes n)) ++ (delimit (encodeNat b) ++ encodeNat k))
  have hcat : bitEncode (light es ++ spokes n) = bitEncode (light es) ++ bitEncode (spokes n) := by
    change (((light es ++ spokes n).map bitEncode).map delimit).flatten = _
    rw [List.map_append, List.map_append, List.flatten_append]
    rfl
  rw [hcat]

private theorem lift_correct (x : Bits) {n k b : ℕ} {es : List (ℕ × ℕ)} (hn : es.Nodup)
    (hb : ∀ a ∈ es, a.1 < a.2 ∧ a.2 < n) (hbudget : b ≤ es.length) (h : n ≤ x.length + 2) :
    let y := bitEncode ((n, MinimumKCut.unitEdges es, k, b) : MinimumKCut.MinimumKCutInstance)
    MinimumKCut.minimumKCutDec y =
      minimumSpanningTreeDeletingKEdgesDec (liftBits (delimit x ++ y)) := by
  classical
  dsimp only
  rw [liftBits_encode _ _ _ _ _ h]
  apply Bool.eq_iff_iff.mpr
  simp only [MinimumKCut.minimumKCutDec, bitDecode_bitEncode, decide_eq_true_eq,
    unit_wellFormed hn hb]
  by_cases hk : 2 ≤ k ∧ k ≤ n
  · have hp : 0 < k := by have := hk.1; omega
    have hw : WellFormed (lifted n es k b) :=
      ⟨simple_lifted hn hb, connected_with_spokes (fun _ he => List.mem_append_right _ he), hp⟩
    rw [ite_eq_left hk, minimumSpanningTreeDeletingKEdgesDec, bitDecode_bitEncode,
      decide_eq_true_eq]
    simpa only [hk, true_and, hw] using feasible_lifted hn hb hp hbudget
  · simp [hk, show minimumSpanningTreeDeletingKEdgesDec [] = false from rfl]

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

private def reduceMST (x : Bits) :=
  if (cliqueToDensest x).isEmpty then [] else liftBits (delimit x ++ MinimumKCut.reduce x)

private theorem polyReduceMST : IsPolyTime reduceMST := by
  have hid : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  exact polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [])
    ((polyPack hid MinimumKCut.polyReduce).comp polyLiftBits)

private theorem reduceMST_correct (x : Bits) :
    cliqueDec x = minimumSpanningTreeDeletingKEdgesDec (reduceMST x) := by
  have reject : minimumSpanningTreeDeletingKEdgesDec [] = false := rfl
  have noDensest (h : cliqueToDensest x = []) : cliqueDec x =
      minimumSpanningTreeDeletingKEdgesDec (reduceMST x) := by
    rw [cliqueDec_eq_densestKSubgraphDec, h]
    simp only [reduceMST, h, List.isEmpty_nil, ite_true, reject]
    rfl
  cases hx : decodeKG x with
  | none => exact noDensest (by simp [cliqueToDensest, hx])
  | some a =>
    obtain ⟨k, n, bs⟩ := a
    by_cases hb : bs.length = (pairs n).length
    · let es := edgesOfBits n bs
      have hy : cliqueToDensest x = bitEncode (n, es, k, k.choose 2) := by
        simp [cliqueToDensest, hx, hb, es]
      have hy' : (bitEncode (n, es, k, k.choose 2)).isEmpty = false := by
        change (delimit (encodeNat n) ++ _).isEmpty = false
        cases encodeNat n <;> rfl
      have hxe := decodeKG_eq_some_iff.mp hx
      subst x
      simp only [MinimumKCut.reduce_correct, reduceMST, hy, hy', Bool.false_eq_true, ite_false,
        MinimumKCut.reduce, MinimumKCut.convert_eq]
      by_cases hk : k = 0
      · rw [ite_eq_left hk]
        exact lift_correct _ (es := []) (by simp) (by simp) (by simp) (by omega)
      rw [ite_eq_right hk]
      by_cases hsmall : es.length < k.choose 2
      · rw [ite_eq_left hsmall]
        have hl : liftBits (delimit (encodeKG k n bs) ++ []) = [] := by
          simp only [liftBits, afterFrame_delimit]
          rfl
        rw [hl, reject]
        rfl
      rw [ite_eq_right hsmall]
      exact lift_correct _ ((pairs_nodup n).sublist (edges_sublist n bs))
        (fun e he => ⟨(edge_increasing (n := n) (bits := bs) he).1,
          (edge_increasing (n := n) (bits := bs) he).2.trans (Nat.lt_succ_self n)⟩)
        (Nat.sub_le ..) (by simp [encodeKG]; omega)
    · exact noDensest (by simp [cliqueToDensest, hx, hb])

/-- **SAT reduces to MINIMUM SPANNING TREE DELETING K EDGES.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Frederickson and Solis-Oba (1999); Liang (2001); Crescenzi
and Kann, MAXIMUM MINIMUM SPANNING TREE DELETING K EDGES. -/
public theorem satDec_polyManyOneRed_minimumSpanningTreeDeletingKEdges :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumSpanningTreeDeletingKEdgesDec :=
  satDec_polyManyOneRed_cliqueDec.trans ⟨reduceMST, polyReduceMST, reduceMST_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdges
