/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Klavžar–Rajapakse–Gutman Szeged–Wiener theorem

For every connected graph the Szeged index is at least the Wiener index, with equality exactly
when every block of the graph is a complete graph; in particular the two indices coincide on
trees.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)

/-- **Nonseparable vertex set.** A set $B$ of vertices of a simple graph $G$ is nonseparable if
the subgraph of $G$ induced by $B$ is connected, which in particular makes $B$ nonempty, and has
no cut vertex of its own: whenever $B$ has a vertex other than $x \in B$, the subgraph induced by
$B \setminus \{x\}$ is connected.

Source: R. Diestel, *Graph Theory*, 6th ed., Springer, 2025 (Section 3.1, p. 64) (not read;
unverified), for blocks as the maximal connected subgraphs that have no cut vertex of its own.
The condition here, the one before maximality, for induced subgraphs, is derived here. -/
def IsNonseparableVertexSet {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  (G.induce B).Connected ∧ ∀ x ∈ B, (∃ y ∈ B, y ≠ x) → (G.induce (B \ {x})).Connected

/-- **Block.** A block of a simple graph $G$ is a maximal connected subgraph that has no cut
vertex of its own. It is recorded here by its vertex set $B$: $B$ is nonseparable and no
strictly larger vertex set is nonseparable.

Source: R. Diestel, *Graph Theory*, 6th ed., Springer, 2025 (Section 3.1, p. 64) (not read;
unverified). -/
def IsBlockVertexSet {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  IsNonseparableVertexSet G B ∧
    ∀ B' : Set V, IsNonseparableVertexSet G B' → B ⊆ B' → B' = B

section SzegedWienerHelpers

open Classical in
private noncomputable def sepEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter fun e =>
    ∃ a b : Fin n, e = s(a, b) ∧ G.dist u a < G.dist u b ∧ G.dist v b < G.dist v a

private theorem sepEdges_comm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) : sepEdges G u v = sepEdges G v u := by
  ext e
  simp only [sepEdges, Finset.mem_filter]
  refine ⟨fun ⟨he, a, b, hab, hu, hv⟩ => ⟨he, b, a, hab.trans (Sym2.eq_swap), hv, hu⟩,
    fun ⟨he, a, b, hab, hv, hu⟩ => ⟨he, b, a, hab.trans (Sym2.eq_swap), hu, hv⟩⟩

private theorem mem_sepEdges_mk_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {a b u v : Fin n} (hadj : G.Adj a b) :
    s(a, b) ∈ sepEdges G u v ↔
      (G.dist u a < G.dist u b ∧ G.dist v b < G.dist v a) ∨
        (G.dist u b < G.dist u a ∧ G.dist v a < G.dist v b) := by
  have he : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
  simp only [sepEdges, Finset.mem_filter, he, true_and]
  constructor
  · rintro ⟨c, d, hcd, hu, hv⟩
    rw [Sym2.eq_iff] at hcd
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact ⟨a, b, rfl, hu, hv⟩
    · exact ⟨b, a, Sym2.eq_swap, hu, hv⟩

private theorem szegedIndexOfGraph_eq_sum_sepEdges {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    szegedIndexOfGraph G =
      ∑ u : Fin n, ∑ v : Fin n, if u < v then (sepEdges G u v).card else 0 := by
  classical
  have hrhs_swap :
      (∑ u : Fin n, ∑ v : Fin n, if u < v then (sepEdges G u v).card else 0) =
      ∑ e ∈ G.edgeFinset, ∑ u : Fin n, ∑ v : Fin n,
        if u < v ∧ e ∈ sepEdges G u v then 1 else 0 := by
    have hcard : ∀ u v : Fin n, (if u < v then (sepEdges G u v).card else 0) =
        ∑ e ∈ G.edgeFinset, if u < v ∧ e ∈ sepEdges G u v then 1 else 0 := by
      intro u v
      by_cases huv : u < v
      · simp only [huv, ↓reduceIte, true_and, Finset.sum_boole, Nat.cast_id]
        congr 1
        ext e
        simp only [Finset.mem_filter, sepEdges]
        exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
      · simp [huv]
    simp_rw [hcard]
    have hswap1 :
        (∑ u : Fin n, ∑ v : Fin n, ∑ e ∈ G.edgeFinset,
          if u < v ∧ e ∈ sepEdges G u v then 1 else 0) =
        ∑ u : Fin n, ∑ e ∈ G.edgeFinset, ∑ v : Fin n,
          if u < v ∧ e ∈ sepEdges G u v then 1 else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
  have hedge_sum :
      (∑ e ∈ G.edgeFinset, ∑ u : Fin n, ∑ v : Fin n,
        if u < v ∧ e ∈ sepEdges G u v then 1 else 0) =
      ∑ a : Fin n, ∑ b : Fin n, if a < b ∧ G.Adj a b then
        ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ s(a, b) ∈ sepEdges G u v then 1 else 0
      else 0 := by
    have hrhs :
        (∑ a : Fin n, ∑ b : Fin n, if a < b ∧ G.Adj a b then
          ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ s(a, b) ∈ sepEdges G u v then 1 else 0
        else 0) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2),
            ∑ u : Fin n, ∑ v : Fin n,
              if u < v ∧ s(p.1, p.2) ∈ sepEdges G u v then 1 else 0 := by
      rw [Finset.sum_filter, ← Finset.sum_product']
    rw [hrhs]
    refine (Finset.sum_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact G.mem_edgeFinset.mpr hp.2.2
    · intro p₁ hp₁ p₂ hp₂ h
      rw [Finset.mem_filter] at hp₁ hp₂
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have hlt1 := hp₁.2.1
        have hlt2 := hp₂.2.1
        rw [h1, h2] at hlt1
        exact lt_asymm hlt1 hlt2
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeFinset.mp he
        rcases lt_trichotomy a b with hab | rfl | hba
        · refine ⟨(a, b), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hab, hadj⟩,
            rfl⟩
        · exact absurd rfl (G.ne_of_adj hadj)
        · refine ⟨(b, a), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              hba, hadj.symm⟩, Sym2.eq_swap⟩
    · intro _ _; rfl
  have hterm : ∀ a b : Fin n, G.Adj a b →
      (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ s(a, b) ∈ sepEdges G u v then 1 else 0) =
      szegedCloserVertexCount G a b * szegedCloserVertexCount G b a := by
    intro a b hadj
    let A : Finset (Fin n) := Finset.univ.filter fun w => G.dist w a < G.dist w b
    let B : Finset (Fin n) := Finset.univ.filter fun w => G.dist w b < G.dist w a
    have hA : szegedCloserVertexCount G a b = A.card := by
      unfold szegedCloserVertexCount
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hB : szegedCloserVertexCount G b a = B.card := by
      unfold szegedCloserVertexCount
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro w hwA hwB
      rw [Finset.mem_filter] at hwA hwB
      exact lt_asymm hwA.2 hwB.2
    rw [hA, hB, ← Finset.card_product]
    have hcard_rhs :
        (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ s(a, b) ∈ sepEdges G u v then 1 else 0) =
        ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n => p.1 < p.2 ∧ s(a, b) ∈ sepEdges G p.1 p.2)).card := by
      rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hcard_rhs]
    refine (Finset.card_bij (fun p _ => if p.1 < p.2 then p else (p.2, p.1))
      ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      have hp1 : p.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.2⟩
      have hp2 : p.2 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2⟩
      have hne : p.1 ≠ p.2 := fun h =>
        Finset.disjoint_left.mp hdisj hp1 (h ▸ hp2)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      by_cases hlt : p.1 < p.2
      · simp only [hlt, ↓reduceIte, true_and, mem_sepEdges_mk_iff G hadj]
        exact Or.inl
          ⟨by simpa only [SimpleGraph.dist_comm (u := a) (v := p.1)] using hp.1.2,
           by simpa only [SimpleGraph.dist_comm (u := b) (v := p.2)] using hp.2.2⟩
      · have hlt' : p.2 < p.1 := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
        simp only [hlt, ↓reduceIte, hlt', true_and, mem_sepEdges_mk_iff G hadj]
        exact Or.inr
          ⟨by simpa only [SimpleGraph.dist_comm (u := b) (v := p.2)] using hp.2.2,
           by simpa only [SimpleGraph.dist_comm (u := a) (v := p.1)] using hp.1.2⟩
    · intro p₁ hp₁ p₂ hp₂ h
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp₁ hp₂
      have hp1A : p₁.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁.1.2⟩
      have hp1B : p₁.2 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁.2.2⟩
      have hp2A : p₂.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂.1.2⟩
      have hp2B : p₂.2 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂.2.2⟩
      by_cases h1 : p₁.1 < p₁.2 <;> by_cases h2 : p₂.1 < p₂.2
      · simpa [h1, h2] using h
      · simp only [h1, ↓reduceIte, h2] at h
        exfalso
        exact Finset.disjoint_left.mp hdisj hp1A ((congrArg Prod.fst h) ▸ hp2B)
      · simp only [h1, ↓reduceIte, h2] at h
        exfalso
        exact Finset.disjoint_left.mp hdisj hp2A ((congrArg Prod.fst h) ▸ hp1B)
      · simp only [h1, ↓reduceIte, h2] at h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      rw [Finset.mem_filter] at hq
      rw [mem_sepEdges_mk_iff G hadj] at hq
      rcases hq.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨(q.1, q.2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa only [SimpleGraph.dist_comm (u := q.1) (v := a)] using h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa only [SimpleGraph.dist_comm (u := q.2) (v := b)] using h2⟩⟩, ?_⟩
        simp [hq.2.1]
      · have hnq : ¬ q.2 < q.1 := not_lt_of_gt hq.2.1
        refine ⟨(q.2, q.1), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa only [SimpleGraph.dist_comm (u := q.2) (v := a)] using h2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa only [SimpleGraph.dist_comm (u := q.1) (v := b)] using h1⟩⟩, ?_⟩
        simp [hnq]
  rw [hrhs_swap, hedge_sum, szegedIndexOfGraph]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · exact (hterm a b h.2).symm
  · rfl

private theorem wienerIndex_eq_sum_dist {n : ℕ} (G : SimpleGraph (Fin n)) :
    wienerIndex G Finset.univ =
      ∑ u : Fin n, ∑ v : Fin n, if u < v then G.dist u v else 0 := by
  unfold wienerIndex
  let S : Set (Fin n) := (Finset.univ : Finset (Fin n))
  let e : G.induce S ≃g G :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {_ _} => Iff.rfl }
  have h1 : ∀ u ∈ (Finset.univ : Finset (Fin n)).attach,
      (∑ v ∈ (Finset.univ : Finset (Fin n)).attach, if u.1 < v.1 then
        (G.induce S).dist ⟨u.1, Finset.mem_coe.2 u.2⟩
          ⟨v.1, Finset.mem_coe.2 v.2⟩ else 0) =
      ∑ v : Fin n, if u.1 < v then G.dist u.1 v else 0 := by
    intro u _
    have h2 :
        (∑ v ∈ (Finset.univ : Finset (Fin n)).attach, if u.1 < v.1 then
          (G.induce S).dist ⟨u.1, Finset.mem_coe.2 u.2⟩
            ⟨v.1, Finset.mem_coe.2 v.2⟩ else 0) =
        ∑ v ∈ (Finset.univ : Finset (Fin n)).attach,
          if u.1 < v.1 then G.dist u.1 v.1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs
      · exact (e.dist_eq ⟨u.1, Finset.mem_coe.2 u.2⟩
          ⟨v.1, Finset.mem_coe.2 v.2⟩).symm
      · rfl
    rw [h2]
    exact Finset.sum_attach (Finset.univ : Finset (Fin n))
      fun v => if u.1 < v then G.dist u.1 v else 0
  rw [Finset.sum_congr rfl h1]
  exact Finset.sum_attach (Finset.univ : Finset (Fin n))
    fun u => ∑ v : Fin n, if u < v then G.dist u v else 0

private theorem dist_eq_add_one_of_shortest_walk_cons {V : Type*} {G : SimpleGraph V}
    {u w v z : V} {hadj : G.Adj u w} {q : G.Walk w v}
    (hp : (SimpleGraph.Walk.cons hadj q).length = G.dist u v) (hz : z ∈ q.support) :
    G.dist u z = G.dist w z + 1 := by
  classical
  have hq1_sub : (SimpleGraph.Walk.cons hadj (q.takeUntil z hz)).IsSubwalk
      (SimpleGraph.Walk.cons hadj q) := by
    refine ⟨.nil, q.dropUntil z hz, ?_⟩
    simp [SimpleGraph.Walk.cons_append]
  have hq2_sub : (q.takeUntil z hz).IsSubwalk (SimpleGraph.Walk.cons hadj q) :=
    (q.isSubwalk_takeUntil hz).cons hadj
  have hl1 := SimpleGraph.length_eq_dist_of_subwalk hp hq1_sub
  have hl2 := SimpleGraph.length_eq_dist_of_subwalk hp hq2_sub
  rw [SimpleGraph.Walk.length_cons] at hl1
  omega

private theorem mem_sepEdges_of_mem_shortest_edges {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ∀ {u v : Fin n} (p : G.Walk u v), p.length = G.dist u v →
      ∀ {e : Sym2 (Fin n)}, e ∈ p.edges → e ∈ sepEdges G u v
  | _, _, .nil, _, _, he => by simp at he
  | u, v, .cons (v := w) hadj q, hp, e, he => by
    have hq_sub : q.IsSubwalk (SimpleGraph.Walk.cons hadj q) :=
      SimpleGraph.Walk.isSubwalk_cons q hadj
    have hq_len : q.length = G.dist w v :=
      SimpleGraph.length_eq_dist_of_subwalk hp hq_sub
    rcases (by rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he; exact he) with
        rfl | heq
    · rw [mem_sepEdges_mk_iff G hadj]
      refine Or.inl ⟨?_, ?_⟩
      · rw [SimpleGraph.dist_self]
        exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).symm ▸ Nat.one_pos
      · have hduv : G.dist u v = G.dist w v + 1 := by
          rw [← hp, SimpleGraph.Walk.length_cons, hq_len]
        rw [SimpleGraph.dist_comm (u := v) (v := w),
          SimpleGraph.dist_comm (u := v) (v := u)]
        omega
    · have ih_e := mem_sepEdges_of_mem_shortest_edges G q hq_len heq
      simp only [sepEdges, Finset.mem_filter] at ih_e
      rcases ih_e with ⟨hmem, a, b, rfl, hwa, hvb⟩
      have ha_adj_b : G.Adj a b := G.mem_edgeFinset.mp hmem
      have ha_sup : a ∈ q.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges q heq
      have hb_sup : b ∈ q.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges q heq
      have hda := dist_eq_add_one_of_shortest_walk_cons hp ha_sup
      have hdb := dist_eq_add_one_of_shortest_walk_cons hp hb_sup
      rw [mem_sepEdges_mk_iff G ha_adj_b]
      exact Or.inl ⟨by omega, hvb⟩

private theorem card_edges_toFinset_of_shortest {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) :
    p.edges.toFinset.card = G.dist u v := by
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  rw [List.toFinset_card_of_nodup hpath.edges_nodup, SimpleGraph.Walk.length_edges, hp]

private theorem dist_le_card_sepEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (u v : Fin n) : G.dist u v ≤ (sepEdges G u v).card := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  rw [← card_edges_toFinset_of_shortest p hp]
  refine Finset.card_le_card fun e he => ?_
  rw [List.mem_toFinset] at he
  exact mem_sepEdges_of_mem_shortest_edges G p hp he

private theorem wienerIndex_le_szegedIndexOfGraph_aux {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.Connected) :
    wienerIndex G Finset.univ ≤ szegedIndexOfGraph G := by
  rw [wienerIndex_eq_sum_dist, szegedIndexOfGraph_eq_sum_sepEdges]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  split_ifs with huv
  · exact dist_le_card_sepEdges G hG u v
  · exact le_rfl

private theorem sepEdges_eq_edges_of_shortest_of_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.Connected)
    (hEq : szegedIndexOfGraph G = wienerIndex G Finset.univ)
    {u v : Fin n} (p : G.Walk u v) (hp : p.length = G.dist u v) :
    sepEdges G u v = p.edges.toFinset := by
  have hle : ∀ a b : Fin n,
      (if a < b then G.dist a b else 0) ≤
        (if a < b then (sepEdges G a b).card else 0) := by
    intro a b
    split_ifs
    · exact dist_le_card_sepEdges G hG a b
    · exact le_rfl
  have hsum :
      (∑ a : Fin n, ∑ b : Fin n, if a < b then (sepEdges G a b).card else 0) =
      ∑ a : Fin n, ∑ b : Fin n, if a < b then G.dist a b else 0 := by
    rw [← szegedIndexOfGraph_eq_sum_sepEdges, ← wienerIndex_eq_sum_dist, hEq]
  have hcard_eq : (sepEdges G u v).card = G.dist u v := by
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have h1 := (Finset.sum_eq_sum_iff_of_le fun a _ => Finset.sum_le_sum fun b _ =>
        hle a b).mp hsum.symm u (Finset.mem_univ u)
      have h2 := (Finset.sum_eq_sum_iff_of_le fun b _ => hle u b).mp h1
        v (Finset.mem_univ v)
      simpa [huv] using h2.symm
    · rw [SimpleGraph.dist_self, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      simp only [sepEdges, Finset.mem_filter] at he
      rcases he with ⟨_, a, b, _, h1, h2⟩
      omega
    · have h1 := (Finset.sum_eq_sum_iff_of_le fun a _ => Finset.sum_le_sum fun b _ =>
        hle a b).mp hsum.symm v (Finset.mem_univ v)
      have h2 := (Finset.sum_eq_sum_iff_of_le fun b _ => hle v b).mp h1
        u (Finset.mem_univ u)
      rw [sepEdges_comm, SimpleGraph.dist_comm]
      simpa [hvu] using h2.symm
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro e he
    rw [List.mem_toFinset] at he
    exact mem_sepEdges_of_mem_shortest_edges G p hp he
  · rw [card_edges_toFinset_of_shortest p hp, hcard_eq]

private theorem cycle_isNonseparable {V : Type*} (G : SimpleGraph V) {v : V}
    (c : G.Walk v v) (hc : c.IsCycle) :
    IsNonseparableVertexSet G { w : V | w ∈ c.support } := by
  classical
  let S : Set V := { w : V | w ∈ c.support }
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨v, c.start_mem_support⟩, fun w => ?_⟩
    have hw : w.1 ∈ c.support := w.2
    let p := (c.takeUntil w.1 hw).induce S fun z hz =>
      c.support_takeUntil_subset_support hw hz
    exact ⟨p⟩
  · intro x hx _
    let c' := c.rotate x hx
    have hc'_cyc : c'.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
      refine ⟨(c.rotate_edges x hx).perm.nodup_iff.mpr hc.edges_nodup, ?_,
        (c.support_rotate x hx).perm.nodup_iff.mpr hc.support_nodup⟩
      intro hnil
      have hl : c'.length = 0 := by rw [hnil, SimpleGraph.Walk.length_nil]
      rw [c.length_rotate x hx] at hl
      have hlen := hc.three_le_length
      omega
    cases hrot : c' with
    | nil =>
      rw [hrot] at hc'_cyc
      exact absurd rfl hc'_cyc.ne_nil
    | @cons _ y _ hadj q =>
      have hlen : 2 ≤ q.length := by
        have h3 := hc'_cyc.three_le_length
        rw [hrot, SimpleGraph.Walk.length_cons] at h3
        omega
      have hq_path : q.IsPath := by
        have hc_cons : (SimpleGraph.Walk.cons hadj q).IsCycle := hrot ▸ hc'_cyc
        simpa [SimpleGraph.Walk.tail_cons, SimpleGraph.Walk.isPath_copy] using
          hc_cons.isPath_tail
      cases hqrev : q.reverse with
      | nil =>
        have : q.length = 0 := by
          rw [← SimpleGraph.Walk.length_reverse, hqrev, SimpleGraph.Walk.length_nil]
        omega
      | @cons _ y' _ hadj' q' =>
        have hqrev_path : (SimpleGraph.Walk.cons hadj' q').IsPath := by
          rw [← hqrev]
          exact hq_path.reverse
        have hx_not : x ∉ q'.support :=
          ((SimpleGraph.Walk.cons_isPath_iff hadj' q').mp hqrev_path).2
        have hq'_sup : ∀ z ∈ q'.support, z ∈ S \ {x} := by
          intro z hz
          have hz_rev : z ∈ q.reverse.support := by
            rw [hqrev]
            exact List.mem_cons_of_mem _ hz
          have hz_q : z ∈ q.support := by
            rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse]
            exact hz_rev
          have hz_c' : z ∈ c'.support := by
            rw [hrot]
            exact List.mem_cons_of_mem _ hz_q
          have hz_c : z ∈ c.support := (c.mem_support_rotate_iff x hx).mp hz_c'
          have hzx : z ≠ x := fun h => hx_not (h ▸ hz)
          exact ⟨hz_c, hzx⟩
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        have hy' : y' ∈ S \ {x} := hq'_sup y' q'.start_mem_support
        refine ⟨⟨y', hy'⟩, fun w => ?_⟩
        have hw_c' : w.1 ∈ c'.support := (c.mem_support_rotate_iff x hx).mpr w.2.1
        have hw_q : w.1 ∈ q.support := by
          rw [hrot] at hw_c'
          exact (List.mem_cons.mp hw_c').resolve_left w.2.2
        have hw_rev : w.1 ∈ (SimpleGraph.Walk.cons hadj' q').support := by
          rw [← hqrev, SimpleGraph.Walk.support_reverse, List.mem_reverse]
          exact hw_q
        have hw_q' : w.1 ∈ q'.support := (List.mem_cons.mp hw_rev).resolve_left w.2.2
        let pw : (G.induce (S \ {x})).Walk ⟨y', hy'⟩ w :=
          (q'.takeUntil w.1 hw_q').induce (S \ {x}) fun z hz =>
            hq'_sup z (q'.support_takeUntil_subset_support hw_q' hz)
        exact ⟨pw⟩

private theorem exists_block_superset {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n))
    (hS : IsNonseparableVertexSet G S) :
    ∃ B : Set (Fin n), IsBlockVertexSet G B ∧ S ⊆ B := by
  classical
  let cands : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun T =>
      S ⊆ (T : Set (Fin n)) ∧ IsNonseparableVertexSet G (T : Set (Fin n))
  have hne : cands.Nonempty := by
    refine ⟨S.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa using hS
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image cands Finset.card hne
  rw [Finset.mem_filter] at hB₀
  refine ⟨(B₀ : Set (Fin n)), ⟨hB₀.2.2, fun B' hB' hsub => ?_⟩, hB₀.2.1⟩
  have hB'_in : B'.toFinset ∈ cands := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, by simpa using hB'⟩
    intro x hx
    exact Set.mem_toFinset.mpr (hsub (hB₀.2.1 hx))
  have hle := hmax B'.toFinset hB'_in
  have hsub_fin : B₀ ⊆ B'.toFinset := fun x hx => Set.mem_toFinset.mpr (hsub hx)
  have heq_fin : B₀ = B'.toFinset := Finset.eq_of_subset_of_card_le hsub_fin hle
  ext x
  rw [← Set.mem_toFinset (s := B'), ← heq_fin]
  rfl

private theorem disj_shortest_walks_of_mem_sepEdges {V : Type*} {G : SimpleGraph V}
    {x y u v : V} (hconn : G.Connected)
    (hx : G.dist x u < G.dist x v) (hy : G.dist y v < G.dist y u)
    (A : G.Walk x u) (hA : A.length = G.dist x u)
    (B : G.Walk y v) (hB : B.length = G.dist y v) :
    ∀ w : V, ¬ (w ∈ A.support ∧ w ∈ B.support) := by
  classical
  rintro w ⟨hwA, hwB⟩
  have hAx := SimpleGraph.length_eq_dist_of_subwalk hA (A.isSubwalk_takeUntil hwA)
  have hAu := SimpleGraph.length_eq_dist_of_subwalk hA (A.isSubwalk_dropUntil hwA)
  have hBy := SimpleGraph.length_eq_dist_of_subwalk hB (B.isSubwalk_takeUntil hwB)
  have hBv := SimpleGraph.length_eq_dist_of_subwalk hB (B.isSubwalk_dropUntil hwB)
  have hlenA : (A.takeUntil w hwA).length + (A.dropUntil w hwA).length = G.dist x u := by
    rw [← SimpleGraph.Walk.length_append, A.take_spec hwA, hA]
  have hlenB : (B.takeUntil w hwB).length + (B.dropUntil w hwB).length = G.dist y v := by
    rw [← SimpleGraph.Walk.length_append, B.take_spec hwB, hB]
  have hdxv : G.dist x v ≤ G.dist x w + G.dist w v :=
    hconn.dist_triangle (u := x) (v := w) (w := v)
  have hdyu : G.dist y u ≤ G.dist y w + G.dist w u :=
    hconn.dist_triangle (u := y) (v := w) (w := u)
  omega

private theorem last_mem_support_walk {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {x u : V} (S : Set V) (A : G.Walk x u) (hA : A.IsPath)
    (hhit : ∃ z ∈ A.support, z ∈ S) :
    ∃ a : V, ∃ haA : a ∈ A.support, a ∈ S ∧
      ∀ z, z ∈ (A.dropUntil a haA).support → z ≠ a → z ∉ S := by
  induction A with
  | nil =>
    rcases hhit with ⟨z, hz, hzS⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    refine ⟨z, hz ▸ SimpleGraph.Walk.start_mem_support _, hzS, fun w hw hne => ?_⟩
    have hw_sup : w ∈ (SimpleGraph.Walk.nil (G := G)).support :=
      SimpleGraph.Walk.support_dropUntil_subset_support SimpleGraph.Walk.nil _ hw
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw_sup
    exact absurd (hw_sup.trans hz.symm) hne
  | @cons x₁ x₂ _ hadj A' ih =>
    have hA'_path : A'.IsPath := hA.of_cons
    have hx1_not : x₁ ∉ A'.support := (SimpleGraph.Walk.cons_isPath_iff hadj A').mp hA |>.2
    by_cases hhit' : ∃ z ∈ A'.support, z ∈ S
    · obtain ⟨a, haA', haS, hlastA'⟩ := ih hA'_path hhit'
      have hne : x₁ ≠ a := fun h => hx1_not (h ▸ haA')
      refine ⟨a, List.mem_cons_of_mem _ haA', haS, fun z hz hza => ?_⟩
      have hdrop : (SimpleGraph.Walk.cons hadj A').dropUntil a
          (List.mem_cons_of_mem _ haA') = A'.dropUntil a haA' := by
        simp [SimpleGraph.Walk.dropUntil, hne]
      rw [hdrop] at hz
      exact hlastA' z hz hza
    · rcases hhit with ⟨z₀, hz₀, hz₀S⟩
      have hx1S : x₁ ∈ S := by
        rcases List.mem_cons.mp hz₀ with rfl | hz₀'
        · exact hz₀S
        · exact absurd ⟨z₀, hz₀', hz₀S⟩ hhit'
      refine ⟨x₁, SimpleGraph.Walk.start_mem_support _, hx1S, fun z hz hzx => ?_⟩
      simp only [SimpleGraph.Walk.dropUntil_first] at hz
      rcases List.mem_cons.mp hz with rfl | hzA'
      · exact absurd rfl hzx
      · exact fun hzS => hhit' ⟨z, hzA', hzS⟩

private theorem mem_edges_shortest_of_clique_blocks {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hclique : ∀ B : Set (Fin n), IsBlockVertexSet G B →
      ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b)
    {x y : Fin n} (Q : G.Walk x y) (hQ : Q.length = G.dist x y)
    {e : Sym2 (Fin n)} (he : e ∈ sepEdges G x y) : e ∈ Q.edges := by
  classical
  have hQ_path : Q.IsPath := Q.isPath_of_length_eq_dist hQ
  have he_dup := he
  simp only [sepEdges, Finset.mem_filter] at he_dup
  rcases he_dup with ⟨he_fin, u, v, rfl, hxu, hyv⟩
  have hadj : G.Adj u v := G.mem_edgeFinset.mp he_fin
  obtain ⟨A, hA_path, hA⟩ := hconn.exists_path_of_dist x u
  obtain ⟨B, hB_path, hB⟩ := hconn.exists_path_of_dist y v
  have hdisj := disj_shortest_walks_of_mem_sepEdges hconn hxu hyv A hA B hB
  obtain ⟨a, haA, haQ, hlastA⟩ :=
    last_mem_support_walk { w | w ∈ Q.support } A hA_path
      ⟨x, A.start_mem_support, Q.start_mem_support⟩
  obtain ⟨b, hbB, hbQ, hlastB⟩ :=
    last_mem_support_walk { w | w ∈ Q.support } B hB_path
      ⟨y, B.start_mem_support, Q.end_mem_support⟩
  have hab : a ≠ b := fun h => hdisj a ⟨haA, h ▸ hbB⟩
  have hauv_or_bv : (a = u ∧ b = v) ∨ (a ≠ u ∨ b ≠ v) := by
    by_cases h1 : a = u <;> by_cases h2 : b = v <;> simp [h1, h2]
  rcases hauv_or_bv with ⟨rfl, rfl⟩ | hne_end
  · have huQ : a ∈ Q.support := haQ
    have hvQ : b ∈ Q.support := hbQ
    let q := Q.dropUntil a huQ
    have hv_in_q : b ∈ q.support := by
      by_contra hnot
      have hv_take : b ∈ (Q.takeUntil a huQ).support := by
        have h := hvQ
        rw [← Q.take_spec huQ, SimpleGraph.Walk.mem_support_append_iff] at h
        exact h.resolve_right hnot
      have hl1 := SimpleGraph.length_eq_dist_of_subwalk hQ (Q.isSubwalk_takeUntil huQ)
      have hl2 := SimpleGraph.length_eq_dist_of_subwalk hQ
        (((Q.takeUntil a huQ).isSubwalk_takeUntil hv_take).trans (Q.isSubwalk_takeUntil huQ))
      have hlen_le := (Q.takeUntil a huQ).length_takeUntil_le_length hv_take
      omega
    let q' := q.takeUntil b hv_in_q
    have hq'_sub : q'.IsSubwalk Q :=
      (q.isSubwalk_takeUntil hv_in_q).trans (Q.isSubwalk_dropUntil huQ)
    have hq'_len : q'.length = 1 := by
      rw [SimpleGraph.length_eq_dist_of_subwalk hQ hq'_sub]
      exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have hmem_q' : s(a, b) ∈ q'.edges := by
      cases hq' : q' with
      | nil => simp [hq'] at hq'_len
      | @cons _ w _ hw q'' =>
        rw [hq', SimpleGraph.Walk.length_cons] at hq'_len
        cases q'' with
        | nil => simp [SimpleGraph.Walk.edges_cons]
        | cons _ _ =>
          rw [SimpleGraph.Walk.length_cons] at hq'_len
          omega
    exact SimpleGraph.Walk.edges_dropUntil_subset_edges Q huQ
      (SimpleGraph.Walk.edges_takeUntil_subset_edges q hv_in_q hmem_q')
  · exfalso
    let A' := A.dropUntil a haA
    let B' := (B.dropUntil b hbB).reverse
    let W := A'.append (SimpleGraph.Walk.cons hadj B')
    have hA'_path : A'.IsPath :=
      SimpleGraph.Walk.isPath_of_isSubwalk (A.isSubwalk_dropUntil haA) hA_path
    have hB'_path : B'.IsPath :=
      (SimpleGraph.Walk.isPath_of_isSubwalk (B.isSubwalk_dropUntil hbB) hB_path).reverse
    have hA'_sub : ∀ w ∈ A'.support, w ∈ A.support :=
      fun w hw => A.support_dropUntil_subset_support haA hw
    have hB'_sub : ∀ w ∈ B'.support, w ∈ B.support := fun w hw => by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
      exact B.support_dropUntil_subset_support hbB hw
    have hu_not_B' : u ∉ B'.support := fun hu => hdisj u ⟨A.end_mem_support, hB'_sub u hu⟩
    have hcons_path : (SimpleGraph.Walk.cons hadj B').IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff hadj B').mpr ⟨hB'_path, hu_not_B'⟩
    have hW_disj : A'.support.Disjoint (SimpleGraph.Walk.cons hadj B').support.tail := by
      rw [List.disjoint_left]
      intro w hwA hwB
      rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hwB
      exact hdisj w ⟨hA'_sub w hwA, hB'_sub w hwB⟩
    have hW_path : W.IsPath :=
      (SimpleGraph.Walk.isPath_append A' (SimpleGraph.Walk.cons hadj B')).mpr
        ⟨hA'_path, hcons_path.tail, hW_disj⟩
    have hW_len : 2 ≤ W.length := by
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
      rcases hne_end with hau | hbv
      · have hpos : 0 < A'.length := by
          by_contra h0
          rw [not_lt, Nat.le_zero, SimpleGraph.Walk.length_eq_zero_iff] at h0
          exact hau (hA'_path.nil_iff_eq.mp h0)
        omega
      · have hpos : 0 < B'.length := by
          by_contra h0
          rw [not_lt, Nat.le_zero, SimpleGraph.Walk.length_eq_zero_iff] at h0
          exact hbv (hB'_path.nil_iff_eq.mp h0).symm
        omega
    have hW_int : ∀ w ∈ W.support, w ≠ a → w ≠ b → w ∉ Q.support := by
      intro w hw hwa hwb
      rw [SimpleGraph.Walk.mem_support_append_iff] at hw
      rcases hw with hwA' | hwB
      · exact hlastA w hwA' hwa
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hwB
        rcases hwB with rfl | hwB'
        · exact hlastA w A'.end_mem_support hwa
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwB'
          exact hlastB w hwB' hwb
    have hQba : ∃ Qba : G.Walk b a, Qba.IsPath ∧ 1 ≤ Qba.length ∧
        ∀ w ∈ Qba.support, w ∈ Q.support := by
      by_cases hb_take : b ∈ (Q.takeUntil a haQ).support
      · let Pba := (Q.takeUntil a haQ).dropUntil b hb_take
        have hPba_path : Pba.IsPath := SimpleGraph.Walk.isPath_of_isSubwalk
          ((Q.takeUntil a haQ).isSubwalk_dropUntil hb_take)
          (SimpleGraph.Walk.isPath_of_isSubwalk (Q.isSubwalk_takeUntil haQ) hQ_path)
        refine ⟨Pba, hPba_path, ?_, fun w hw => ?_⟩
        · rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero, ne_eq, SimpleGraph.Walk.length_eq_zero_iff]
          intro h
          exact hab (hPba_path.nil_iff_eq.mp h).symm
        · exact Q.support_takeUntil_subset_support haQ
            ((Q.takeUntil a haQ).support_dropUntil_subset_support hb_take hw)
      · have hb_drop : b ∈ (Q.dropUntil a haQ).support := by
          have h : b ∈ Q.support := hbQ
          rw [← Q.take_spec haQ, SimpleGraph.Walk.mem_support_append_iff] at h
          exact h.resolve_left hb_take
        let Pab := (Q.dropUntil a haQ).takeUntil b hb_drop
        let Pba := Pab.reverse
        have hPba_path : Pba.IsPath := (SimpleGraph.Walk.isPath_of_isSubwalk
          ((Q.dropUntil a haQ).isSubwalk_takeUntil hb_drop)
          (SimpleGraph.Walk.isPath_of_isSubwalk (Q.isSubwalk_dropUntil haQ) hQ_path)).reverse
        refine ⟨Pba, hPba_path, ?_, fun w hw => ?_⟩
        · rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero, ne_eq, SimpleGraph.Walk.length_eq_zero_iff]
          intro h
          exact hab (hPba_path.nil_iff_eq.mp h).symm
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
          exact Q.support_dropUntil_subset_support haQ
            ((Q.dropUntil a haQ).support_takeUntil_subset_support hb_drop hw)
    obtain ⟨Qba, hQba_path, hQba_len, hQba_sup⟩ := hQba
    let c : G.Walk a a := W.append Qba
    have hc_cyc : c.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, ?_⟩
      · cases hW_cons : W with
        | nil => simp [hW_cons] at hW_len
        | @cons _ a1 _ ha1 Wtail =>
          have hW_tail_path : Wtail.IsPath := by
            have := hW_path
            rw [hW_cons] at this
            exact this.of_cons
          have ha_not_Wtail : a ∉ Wtail.support := by
            have := hW_path
            rw [hW_cons] at this
            exact ((SimpleGraph.Walk.cons_isPath_iff ha1 Wtail).mp this).2
          have hdisj_tail : Wtail.support.dropLast.Disjoint Qba.support := by
            rw [List.disjoint_left]
            intro w hwW hwQ
            have hw_in_W : w ∈ W.support := by
              rw [hW_cons]
              exact List.mem_cons_of_mem _ (List.dropLast_subset _ hwW)
            have hwa : w ≠ a := fun h => ha_not_Wtail (h ▸ List.dropLast_subset _ hwW)
            have hwb : w ≠ b := by
              intro rfl
              have hnodup := hW_tail_path.support_nodup
              rw [← Wtail.dropLast_support_concat, List.nodup_append'] at hnodup
              exact hnodup.2.2 hwW (by simp)
            exact hW_int w hw_in_W hwa hwb (hQba_sup w hwQ)
          change (W.append Qba).tail.IsPath
          rw [hW_cons, SimpleGraph.Walk.cons_append]
          simp only [SimpleGraph.Walk.getVert_cons_succ,
            SimpleGraph.Walk.tail_cons, SimpleGraph.Walk.isPath_copy]
          rw [SimpleGraph.Walk.isPath_append']
          exact ⟨hW_tail_path.dropLast, hQba_path, hdisj_tail⟩
      · simp only [c, SimpleGraph.Walk.length_append]
        omega
    obtain ⟨B₀, hB₀, hS_sub⟩ := exists_block_superset G { w | w ∈ c.support }
      (cycle_isNonseparable G c hc_cyc)
    have haB₀ : a ∈ B₀ := hS_sub c.start_mem_support
    have hbB₀ : b ∈ B₀ := hS_sub (by
      change b ∈ (W.append Qba).support
      rw [SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl W.end_mem_support)
    have huB₀ : u ∈ B₀ := hS_sub (by
      change u ∈ (W.append Qba).support
      rw [SimpleGraph.Walk.mem_support_append_iff]
      refine Or.inl ?_
      change u ∈ (A'.append (SimpleGraph.Walk.cons hadj B')).support
      rw [SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl A'.end_mem_support)
    have hvB₀ : v ∈ B₀ := hS_sub (by
      change v ∈ (W.append Qba).support
      rw [SimpleGraph.Walk.mem_support_append_iff]
      refine Or.inl ?_
      change v ∈ (A'.append (SimpleGraph.Walk.cons hadj B')).support
      rw [SimpleGraph.Walk.mem_support_append_iff]
      refine Or.inr ?_
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      exact Or.inr B'.start_mem_support)
    rcases hne_end with hau | hbv
    · have hav : a ≠ v := fun h => hdisj a ⟨haA, h ▸ B.end_mem_support⟩
      have hadj_av : G.Adj a v := hclique B₀ hB₀ a haB₀ v hvB₀ hav
      have hAx := SimpleGraph.length_eq_dist_of_subwalk hA (A.isSubwalk_takeUntil haA)
      have hAu := SimpleGraph.length_eq_dist_of_subwalk hA (A.isSubwalk_dropUntil haA)
      have hlenA : (A.takeUntil a haA).length + (A.dropUntil a haA).length = G.dist x u := by
        rw [← SimpleGraph.Walk.length_append, A.take_spec haA, hA]
      have hau_pos : 0 < G.dist a u := hconn.pos_dist_of_ne hau
      have hdv_le : G.dist x v ≤ G.dist x a + 1 := by
        have := hconn.dist_triangle (u := x) (v := a) (w := v)
        have hadj_dist : G.dist a v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_av
        omega
      omega
    · have hbu : b ≠ u := fun h => hdisj b ⟨h ▸ A.end_mem_support, hbB⟩
      have hadj_bu : G.Adj b u := hclique B₀ hB₀ b hbB₀ u huB₀ hbu
      have hBy := SimpleGraph.length_eq_dist_of_subwalk hB (B.isSubwalk_takeUntil hbB)
      have hBv := SimpleGraph.length_eq_dist_of_subwalk hB (B.isSubwalk_dropUntil hbB)
      have hlenB : (B.takeUntil b hbB).length + (B.dropUntil b hbB).length = G.dist y v := by
        rw [← SimpleGraph.Walk.length_append, B.take_spec hbB, hB]
      have hbv_pos : 0 < G.dist b v := hconn.pos_dist_of_ne hbv
      have hdu_le : G.dist y u ≤ G.dist y b + 1 := by
        have := hconn.dist_triangle (u := y) (v := b) (w := u)
        have hadj_dist : G.dist b u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_bu
        omega
      omega

private theorem szeged_eq_wiener_of_clique_blocks {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.Connected)
    (hclique : ∀ B : Set (Fin n), IsBlockVertexSet G B →
      ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b) :
    szegedIndexOfGraph G = wienerIndex G Finset.univ := by
  rw [szegedIndexOfGraph_eq_sum_sepEdges, wienerIndex_eq_sum_dist]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hxy
  · obtain ⟨Q, hQ⟩ := hG.exists_walk_length_eq_dist x y
    have heq : sepEdges G x y = Q.edges.toFinset := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro e he
        rw [List.mem_toFinset]
        exact mem_edges_shortest_of_clique_blocks G hG hclique Q hQ he
      · rw [card_edges_toFinset_of_shortest Q hQ]
        exact dist_le_card_sepEdges G hG x y
    rw [heq, card_edges_toFinset_of_shortest Q hQ]
  · rfl

private theorem exists_dist_two_in_nonseparable {V : Type*} (G : SimpleGraph V)
    {B : Set V} (hB : IsNonseparableVertexSet G B)
    (hnon : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ¬ G.Adj a b) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ m ∈ B,
      G.Adj x m ∧ G.Adj m y ∧ x ≠ y ∧ ¬ G.Adj x y := by
  rcases hnon with ⟨a, ha, b, hb, hab, hnadj⟩
  obtain ⟨p, hp⟩ := hB.1.exists_walk_length_eq_dist ⟨a, ha⟩ ⟨b, hb⟩
  have hlen : 2 ≤ p.length := by
    have hpos : 0 < (G.induce B).dist ⟨a, ha⟩ ⟨b, hb⟩ :=
      hB.1.pos_dist_of_ne (fun h => hab (congrArg Subtype.val h))
    have hne1 : (G.induce B).dist ⟨a, ha⟩ ⟨b, hb⟩ ≠ 1 := by
      intro h1
      rw [SimpleGraph.dist_eq_one_iff_adj] at h1
      exact hnadj h1
    omega
  cases p with
  | nil => simp at hlen
  | @cons _ w1 _ h1 p1 =>
    cases p1 with
    | nil => simp at hlen
    | @cons _ w2 _ h2 p2 =>
      let subw : (G.induce B).Walk ⟨a, ha⟩ w2 :=
        SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil)
      have hsub : subw.IsSubwalk (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 p2)) :=
        ⟨.nil, p2, by simp [subw]⟩
      have hdist2 : (G.induce B).dist ⟨a, ha⟩ w2 = 2 := by
        rw [← SimpleGraph.length_eq_dist_of_subwalk hp hsub]
        rfl
      have hne2 : a ≠ w2.1 := fun h => by
        have : (⟨a, ha⟩ : B) = w2 := Subtype.ext h
        rw [this, SimpleGraph.dist_self] at hdist2
        omega
      have hnadj2 : ¬ G.Adj a w2.1 := fun hadj => by
        have : (G.induce B).dist ⟨a, ha⟩ w2 = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        omega
      exact ⟨a, ha, w2.1, w2.2, w1.1, w1.2, h1, h2, hne2, hnadj2⟩

private def chainWalk {V : Type*} {G : SimpleGraph V} {m : ℕ} (v : ℕ → V)
    (hadj : ∀ i < m, G.Adj (v i) (v (i + 1))) (a : ℕ) :
    ∀ (k : ℕ), a + k ≤ m → G.Walk (v a) (v (a + k))
  | 0, _ => .nil
  | k + 1, hk => (chainWalk v hadj a k (by omega)).concat (hadj (a + k) (by omega))

private theorem chainWalk_length {V : Type*} {G : SimpleGraph V} {m : ℕ} (v : ℕ → V)
    (hadj : ∀ i < m, G.Adj (v i) (v (i + 1))) (a k : ℕ) (hk : a + k ≤ m) :
    (chainWalk v hadj a k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [chainWalk, ih]

private theorem mem_support_chainWalk {V : Type*} {G : SimpleGraph V} {m : ℕ} (v : ℕ → V)
    (hadj : ∀ i < m, G.Adj (v i) (v (i + 1))) (a k : ℕ) (hk : a + k ≤ m) {w : V} :
    w ∈ (chainWalk v hadj a k hk).support ↔ ∃ i, a ≤ i ∧ i ≤ a + k ∧ v i = w := by
  induction k with
  | zero =>
    simp only [chainWalk, SimpleGraph.Walk.support_nil, List.mem_singleton, Nat.add_zero]
    constructor
    · intro hw; exact ⟨a, le_rfl, le_rfl, hw.symm⟩
    · rintro ⟨i, hi1, hi2, rfl⟩
      have hi : i = a := by omega
      subst hi
      rfl
  | succ k ih =>
    simp only [chainWalk, SimpleGraph.Walk.support_concat, List.mem_append,
      List.mem_singleton]
    rw [ih (by omega)]
    constructor
    · rintro (⟨i, h1, h2, rfl⟩ | rfl)
      · exact ⟨i, h1, by omega, rfl⟩
      · exact ⟨a + k + 1, by omega, by omega, rfl⟩
    · rintro ⟨i, h1, h2, rfl⟩
      by_cases hi : i ≤ a + k
      · exact Or.inl ⟨i, h1, hi, rfl⟩
      · have : i = a + k + 1 := by omega
        rw [this]
        exact Or.inr rfl

private theorem mem_edges_chainWalk {V : Type*} {G : SimpleGraph V} {m : ℕ} (v : ℕ → V)
    (hadj : ∀ i < m, G.Adj (v i) (v (i + 1))) (a k : ℕ) (hk : a + k ≤ m)
    {e : Sym2 V} :
    e ∈ (chainWalk v hadj a k hk).edges →
      ∃ i, a ≤ i ∧ i < a + k ∧ e = s(v i, v (i + 1)) := by
  induction k with
  | zero => simp [chainWalk]
  | succ k ih =>
    intro he
    rw [chainWalk, SimpleGraph.Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨i, h1, h2, rfl⟩ := ih (by omega) he
      exact ⟨i, h1, by omega, rfl⟩
    · exact ⟨a + k, by omega, by omega, rfl⟩

private theorem copy_concat {V : Type*} {G : SimpleGraph V} {u u' v v' w w' : V}
    (p : G.Walk u v) (h : G.Adj v w) (hu : u = u') (hv : v = v') (hw : w = w') :
    (p.concat h).copy hu hw = (p.copy hu hv).concat (hv ▸ hw ▸ h) := by
  subst hu hv hw
  rfl

private theorem chainWalk_append {V : Type*} {G : SimpleGraph V} {m : ℕ} (v : ℕ → V)
    (hadj : ∀ i < m, G.Adj (v i) (v (i + 1))) (a k₁ k₂ : ℕ) (hk : a + (k₁ + k₂) ≤ m) :
    (chainWalk v hadj a k₁ (by omega)).append
        ((chainWalk v hadj (a + k₁) k₂ (by omega)).copy rfl
          (congrArg v (Nat.add_assoc a k₁ k₂))) =
      chainWalk v hadj a (k₁ + k₂) hk := by
  induction k₂ with
  | zero => simp [chainWalk]
  | succ k₂ ih =>
    have hmid : v (a + k₁ + k₂) = v (a + (k₁ + k₂)) :=
      congrArg v (Nat.add_assoc a k₁ k₂)
    have hassoc : v (a + k₁ + (k₂ + 1)) = v (a + (k₁ + k₂) + 1) :=
      congrArg v (by omega)
    have hcopy : ((chainWalk v hadj (a + k₁) (k₂ + 1) (by omega)).copy rfl
        (congrArg v (Nat.add_assoc a k₁ (k₂ + 1)))) =
        ((chainWalk v hadj (a + k₁) k₂ (by omega)).copy rfl hmid).concat
          (hmid ▸ hassoc ▸ hadj (a + k₁ + k₂) (by omega)) :=
      copy_concat _ _ rfl hmid hassoc
    rw [hcopy, SimpleGraph.Walk.append_concat, ih (by omega)]
    rfl

private theorem copy_append_right {V : Type*} {G : SimpleGraph V} {u v w w' : V}
    (p : G.Walk u v) (q : G.Walk v w) (hw : w = w') :
    (p.append q).copy rfl hw = p.append (q.copy rfl hw) := by
  subst hw
  rfl

private theorem chainWalk_cast {V : Type*} {G : SimpleGraph V} {m : ℕ} (v : ℕ → V)
    (hadj : ∀ i < m, G.Adj (v i) (v (i + 1))) {a k k' : ℕ} (h : k = k')
    (hk : a + k ≤ m) (hk' : a + k' ≤ m) :
    chainWalk v hadj a k hk =
      (chainWalk v hadj a k' hk').copy rfl (congrArg v (congrArg (a + ·) h.symm)) := by
  subst h
  rfl

private theorem memSdiff {α : Type*} {s : Set α} {a b : α}
    (ha : a ∈ s) (hne : a ≠ b) : a ∈ s \ {b} :=
  ⟨ha, hne⟩

private theorem copy_self_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hu : u = u) (hv : v = v) : p.copy hu hv = p := rfl

private theorem append_copy_mid_right {V : Type*} {G : SimpleGraph V}
    {u v v' w w' : V} (p : G.Walk u v) (q : G.Walk v w)
    (hv : v = v') (hv' : v = v') (hw : w = w') :
    p.append (q.copy rfl hw) = (p.copy rfl hv').append (q.copy hv hw) := by
  subst hv hw
  rfl

private theorem chainWalk_split {V : Type*} {G : SimpleGraph V} {m : ℕ} (v : ℕ → V)
    (hadj : ∀ i < m, G.Adj (v i) (v (i + 1))) {a k₁ k' k₃ a' : ℕ}
    (ha' : a + k₁ = a') (hb1 : a + (k₁ + k') ≤ m) (hb2 : a + (k₁ + k' + k₃) ≤ m)
    {h1 : v (a + k₁) = v a'} {h2 : v (a + (k₁ + k')) = v (a' + k')}
    {h3 : v (a + (k₁ + k') + k₃) = v (a + (k₁ + k' + k₃))} :
    chainWalk v hadj a (k₁ + k' + k₃) hb2 =
      (((chainWalk v hadj a k₁ (by omega)).copy rfl h1).append
        (chainWalk v hadj a' k' (by omega))).append
        ((chainWalk v hadj (a + (k₁ + k')) k₃ (by omega)).copy h2 h3) := by
  subst ha'
  have hmid : v (a + k₁ + k') = v (a + (k₁ + k')) := congrArg v (Nat.add_assoc a k₁ k')
  have h_assoc : ((chainWalk v hadj a k₁ (by omega)).append
      ((chainWalk v hadj (a + k₁) k' (by omega)).copy rfl hmid)).append
      ((chainWalk v hadj (a + (k₁ + k')) k₃ (by omega)).copy rfl h3) =
      (((chainWalk v hadj a k₁ (by omega)).copy rfl h1).append
        (chainWalk v hadj (a + k₁) k' (by omega))).append
        ((chainWalk v hadj (a + (k₁ + k')) k₃ (by omega)).copy h2 h3) := by
    have hmid_eq :
        ((chainWalk v hadj a k₁ (by omega)).append
          ((chainWalk v hadj (a + k₁) k' (by omega)).copy rfl hmid)).copy rfl hmid.symm =
        (chainWalk v hadj a k₁ (by omega)).append
          (chainWalk v hadj (a + k₁) k' (by omega)) := by
      rw [copy_append_right, SimpleGraph.Walk.copy_copy]
      exact congrArg ((chainWalk v hadj a k₁ (by omega)).append)
        (copy_self_eq _ rfl _)
    rw [copy_self_eq _ rfl h1, ← hmid_eq]
    exact append_copy_mid_right _ _ h2 hmid.symm h3
  rw [← h_assoc, chainWalk_append v hadj a k₁ k' hb1,
    chainWalk_append v hadj a (k₁ + k') k₃ hb2]

private theorem chainWalk_isSubwalk {V : Type*} {G : SimpleGraph V} {m : ℕ} (v : ℕ → V)
    (hadj : ∀ i < m, G.Adj (v i) (v (i + 1))) {a k a' k' : ℕ}
    (ha : a ≤ a') (hb : a' + k' ≤ a + k) (hk : a + k ≤ m) :
    (chainWalk v hadj a' k' (by omega)).IsSubwalk (chainWalk v hadj a k hk) := by
  let k₁ := a' - a
  let k₃ := (a + k) - (a' + k')
  have hsum : k₁ + k' + k₃ = k := by omega
  have hb1 : a + (k₁ + k') ≤ m := by omega
  have hb2 : a + (k₁ + k' + k₃) ≤ m := by omega
  have hca' : a + k₁ = a' := by omega
  have h1 : v (a + k₁) = v a' := congrArg v hca'
  have h2 : v (a + (k₁ + k')) = v (a' + k') := congrArg v (by omega)
  have h3a : v (a + (k₁ + k') + k₃) = v (a + (k₁ + k' + k₃)) :=
    congrArg v (Nat.add_assoc a (k₁ + k') k₃)
  have h3b : v (a + (k₁ + k' + k₃)) = v (a + k) := congrArg v (congrArg (a + ·) hsum)
  have h3' : v (a + (k₁ + k') + k₃) = v (a + k) := h3a.trans h3b
  have hcast := chainWalk_cast v hadj hsum.symm hk hb2
  have hsplit := chainWalk_split v hadj hca' hb1 hb2 (h1 := h1) (h2 := h2) (h3 := h3a)
  let P1 := (chainWalk v hadj a k₁ (by omega)).copy rfl h1
  let P3 := (chainWalk v hadj (a + (k₁ + k')) k₃ (by omega)).copy h2 h3'
  refine ⟨P1, P3, ?_⟩
  rw [hcast, hsplit, copy_append_right, SimpleGraph.Walk.copy_copy]

private theorem walk_exists_adj_inc_aux {V : Type*} {G : SimpleGraph V}
    (f : V → ℕ) {b : V} :
    ∀ (k : ℕ) {a : V} (q : G.Walk a b),
      q.length = k → q.length = G.dist a b → f a < f b →
      ∃ u w, G.Adj u w ∧ u ∈ q.support ∧ w ∈ q.support ∧
        s(u, w) ∈ q.edges ∧ f u < f w ∧ G.dist b w < G.dist b u := by
  intro k
  induction k with
  | zero =>
    intro a q hlen _ hfab
    cases q with
    | nil => exact absurd hfab (lt_irrefl _)
    | cons _ _ => simp [SimpleGraph.Walk.length_cons] at hlen
  | succ k ih =>
    intro a q hlen hq hfab
    cases q with
    | nil => simp at hlen
    | @cons _ y _ hadj q' =>
      have hq'_k : q'.length = k := by
        rw [SimpleGraph.Walk.length_cons] at hlen
        omega
      have hq'_sub : q'.IsSubwalk (SimpleGraph.Walk.cons hadj q') :=
        SimpleGraph.Walk.isSubwalk_cons q' hadj
      have hq'_len : q'.length = G.dist y b :=
        SimpleGraph.length_eq_dist_of_subwalk hq hq'_sub
      by_cases hxy : f a < f y
      · have hdb : G.dist b y < G.dist b a := by
          rw [SimpleGraph.dist_comm (u := b) (v := y),
            SimpleGraph.dist_comm (u := b) (v := a),
            ← hq, SimpleGraph.Walk.length_cons, hq'_len]
          omega
        refine ⟨a, y, hadj, SimpleGraph.Walk.start_mem_support _,
          List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _),
          List.mem_cons_self, hxy, hdb⟩
      · obtain ⟨u, w, huw, hu, hw, he, hlt, hdb⟩ := ih q' hq'_k hq'_len (by omega)
        exact ⟨u, w, huw, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hw,
          List.mem_cons_of_mem _ he, hlt, hdb⟩

private theorem walk_exists_adj_inc {V : Type*} {G : SimpleGraph V}
    (f : V → ℕ) {a b : V} (q : G.Walk a b) (hq : q.length = G.dist a b)
    (hfab : f a < f b) :
    ∃ u w, G.Adj u w ∧ u ∈ q.support ∧ w ∈ q.support ∧
      s(u, w) ∈ q.edges ∧ f u < f w ∧ G.dist b w < G.dist b u :=
  walk_exists_adj_inc_aux f q.length q rfl hq hfab

private theorem nonseparable_clique_of_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hEq : szegedIndexOfGraph G = wienerIndex G Finset.univ)
    (B : Set (Fin n)) (hB : IsNonseparableVertexSet G B) :
    ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨x₀, hx₀, y₀, hy₀, m₀, hm₀, hxm₀, hm₀y, hxy₀, hnxy₀⟩ :=
    exists_dist_two_in_nonseparable G hB hnot
  let isTriple (t : Fin n × Fin n × Fin n) : Prop :=
    t.1 ∈ B ∧ t.2.1 ∈ B ∧ t.2.2 ∈ B ∧
      G.Adj t.1 t.2.2 ∧ G.Adj t.2.2 t.2.1 ∧ t.1 ≠ t.2.1 ∧ ¬ G.Adj t.1 t.2.1
  have avoidConn : ∀ t : Fin n × Fin n × Fin n, isTriple t →
      (G.induce (B \ {t.2.2})).Connected := by
    intro t ht
    exact hB.2 t.2.2 ht.2.2.1 ⟨t.1, ht.1, G.ne_of_adj ht.2.2.2.1⟩
  let avoidDist (t : Fin n × Fin n × Fin n) : ℕ :=
    if h : isTriple t then
      (G.induce (B \ {t.2.2})).dist
        ⟨t.1, memSdiff h.1 (G.ne_of_adj h.2.2.2.1)⟩
        ⟨t.2.1, memSdiff h.2.1 (G.ne_of_adj h.2.2.2.2.1).symm⟩
    else 0
  let cands : Finset (Fin n × Fin n × Fin n) := Finset.univ.filter isTriple
  have hcands : cands.Nonempty :=
    ⟨(x₀, y₀, m₀), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hx₀, hy₀, hm₀, hxm₀, hm₀y, hxy₀, hnxy₀⟩⟩
  obtain ⟨t, ht_mem, hmin⟩ := Finset.exists_min_image cands avoidDist hcands
  rw [Finset.mem_filter] at ht_mem
  have ht : isTriple t := ht_mem.2
  let x := t.1
  let y := t.2.1
  let m := t.2.2
  have hxB : x ∈ B := ht.1
  have hyB : y ∈ B := ht.2.1
  have hmB : m ∈ B := ht.2.2.1
  have hxm : G.Adj x m := ht.2.2.2.1
  have hmy : G.Adj m y := ht.2.2.2.2.1
  have hxy_ne : x ≠ y := ht.2.2.2.2.2.1
  have hnxy : ¬ G.Adj x y := ht.2.2.2.2.2.2
  have hxm_ne : x ≠ m := G.ne_of_adj hxm
  have hym_ne : y ≠ m := (G.ne_of_adj hmy).symm
  have hx_diff : x ∈ B \ {m} := memSdiff hxB hxm_ne
  have hy_diff : y ∈ B \ {m} := memSdiff hyB hym_ne
  have hAC : (G.induce (B \ {m})).Connected := avoidConn t ht
  obtain ⟨P, hP_path, hP⟩ := hAC.exists_path_of_dist ⟨x, hx_diff⟩ ⟨y, hy_diff⟩
  obtain ⟨r, hr_def⟩ : ∃ r, r = P.length := ⟨P.length, rfl⟩
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 0 ∨ r = 1 := by omega
    rcases hr1 with h0 | h1
    · rw [hr_def, SimpleGraph.Walk.length_eq_zero_iff] at h0
      exact absurd (congrArg Subtype.val (hP_path.nil_iff_eq.mp h0)) hxy_ne
    · rw [hr_def, hP, SimpleGraph.dist_eq_one_iff_adj] at h1
      exact hnxy h1
  have hdist_xy : G.dist x y = 2 := by
    have hd_le : G.dist x y ≤ 2 :=
      SimpleGraph.dist_le (SimpleGraph.Walk.cons hxm (SimpleGraph.Walk.cons hmy .nil))
    have hgt1 : 1 < G.dist x y := hconn.one_lt_dist_of_ne_of_not_adj hxy_ne hnxy
    omega
  have hr3 : 3 ≤ r := by
    by_contra hlt
    have hr_eq : r = 2 := by omega
    have hP_len2 : P.length = 2 := hr_def.symm.trans hr_eq
    let z := P.getVert 1
    have hxz : G.Adj x z.1 := by
      have h := P.adj_getVert_succ (i := 0) (by omega)
      change G.Adj (P.getVert 0).1 z.1 at h
      have h0 : (P.getVert 0).1 = x := congrArg Subtype.val P.getVert_zero
      rwa [h0] at h
    have hzy : G.Adj z.1 y := by
      have h := P.adj_getVert_succ (i := 1) (by omega)
      change G.Adj z.1 (P.getVert 2).1 at h
      have h2 : (P.getVert 2).1 = y := by
        rw [← hP_len2]
        exact congrArg Subtype.val P.getVert_length
      rwa [h2] at h
    let Q1 : G.Walk x y :=
      SimpleGraph.Walk.cons hxm (SimpleGraph.Walk.cons hmy .nil)
    let Q2 : G.Walk x y :=
      SimpleGraph.Walk.cons hxz (SimpleGraph.Walk.cons hzy .nil)
    have hsep1 := sepEdges_eq_edges_of_shortest_of_eq G hconn hEq Q1
      (by simpa [Q1] using hdist_xy.symm)
    have hsep2 := sepEdges_eq_edges_of_shortest_of_eq G hconn hEq Q2
      (by simpa [Q2] using hdist_xy.symm)
    have hmem_e : s(x, z.1) ∈ sepEdges G x y := by
      rw [hsep2]
      simp [Q2]
    rw [hsep1] at hmem_e
    simp only [Q1, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, Sym2.eq_iff] at hmem_e
    rcases hmem_e with (⟨_, hzm⟩ | ⟨hxm', _⟩) | (⟨hxm', _⟩ | ⟨hxy', _⟩)
    · exact z.2.2 hzm
    · exact (G.ne_of_adj hxm) hxm'
    · exact (G.ne_of_adj hxm) hxm'
    · exact hxy_ne hxy'
  have hP_sub : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ r),
      (chainWalk P.getVert (fun i hi => P.adj_getVert_succ hi) a (b - a)
        (by rw [← hr_def]; omega)).IsSubwalk
        (chainWalk P.getVert (fun i hi => P.adj_getVert_succ hi) 0 r
          (by rw [← hr_def]; omega)) :=
    fun a b hab hb => chainWalk_isSubwalk P.getVert (fun i hi => P.adj_getVert_succ hi)
      (Nat.zero_le a) (by omega) (by rw [← hr_def]; omega)
  have hP_dist : ∀ a b : ℕ, a ≤ b → b ≤ r →
      (G.induce (B \ {m})).dist (P.getVert a) (P.getVert b) = b - a := by
    intro a b hab hb
    have h0r :
        (chainWalk P.getVert (fun i hi => P.adj_getVert_succ hi) 0 r
          (by rw [← hr_def]; omega)).length =
        (G.induce (B \ {m})).dist (P.getVert 0) (P.getVert (0 + r)) := by
      rw [chainWalk_length, Nat.zero_add, P.getVert_zero, hr_def, P.getVert_length, hP]
    have hl := SimpleGraph.length_eq_dist_of_subwalk h0r (hP_sub a b hab hb)
    rw [chainWalk_length] at hl
    have heq_v : P.getVert (a + (b - a)) = P.getVert b := by congr 1; omega
    simpa [heq_v] using hl.symm
  obtain ⟨L, hL_def⟩ : ∃ L, L = r + 2 := ⟨r + 2, rfl⟩
  let v : ℕ → Fin n := fun i =>
    if i = 0 then m else if i ≤ r + 1 then (P.getVert (i - 1)).1 else m
  have hv0 : v 0 = m := rfl
  have hv1 : v 1 = x := by
    simp [v, show (1 : ℕ) ≤ r + 1 by omega, P.getVert_zero]
  have hvr1 : v (r + 1) = y := by
    simp only [v, Nat.add_one_ne_zero, ↓reduceIte, le_refl, Nat.add_sub_cancel]
    rw [hr_def]
    exact congrArg Subtype.val P.getVert_length
  have hvL : v L = m := by
    have h1 : L ≠ 0 := by omega
    have h2 : ¬ L ≤ r + 1 := by omega
    simp [v, h1, h2]
  have hadj_v : ∀ i < L, G.Adj (v i) (v (i + 1)) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; rw [hv0, hv1]; exact hxm.symm
    · by_cases hir : i ≤ r
      · have hi1 : i - 1 < P.length := by omega
        have ha : (G.induce (B \ {m})).Adj (P.getVert (i - 1)) (P.getVert (i - 1 + 1)) :=
          P.adj_getVert_succ hi1
        have hstep : i - 1 + 1 = i := by omega
        have hv_i : v i = (P.getVert (i - 1)).1 := by simp [v, hi0, show i ≤ r + 1 by omega]
        have hv_i1 : v (i + 1) = (P.getVert i).1 := by
          simp [v, show i + 1 ≤ r + 1 by omega]
        rw [hv_i, hv_i1, ← hstep]
        exact ha
      · have hir1 : i = r + 1 := by omega
        subst hir1
        rw [hvr1, show r + 1 + 1 = L from hL_def.symm, hvL]
        exact hmy.symm
  have hv_memB : ∀ i, v i ∈ B := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0; exact hmB
    · by_cases hir : i ≤ r + 1
      · have : v i = (P.getVert (i - 1)).1 := by simp [v, hi0, hir]
        rw [this]
        exact (P.getVert (i - 1)).2.1
      · have : v i = m := by simp [v, hi0, hir]
        rw [this]; exact hmB
  have hv_inj : ∀ i j, i < L → j < L → v i = v j → i = j := by
    intro i j hi hj hij
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · exfalso
      have hvj : v j = (P.getVert (j - 1)).1 := by simp [v, hj0, show j ≤ r + 1 by omega]
      rw [hi0, hv0, hvj] at hij
      exact (P.getVert (j - 1)).2.2 hij.symm
    · exfalso
      have hvi : v i = (P.getVert (i - 1)).1 := by simp [v, hi0, show i ≤ r + 1 by omega]
      rw [hj0, hv0, hvi] at hij
      exact (P.getVert (i - 1)).2.2 hij
    · have hvi : v i = (P.getVert (i - 1)).1 := by simp [v, hi0, show i ≤ r + 1 by omega]
      have hvj : v j = (P.getVert (j - 1)).1 := by simp [v, hj0, show j ≤ r + 1 by omega]
      rw [hvi, hvj] at hij
      have heq_sub : P.getVert (i - 1) = P.getVert (j - 1) := Subtype.ext hij
      have := hP_path.getVert_injOn (by simp; omega) (by simp; omega) heq_sub
      omega
  have hv_chordless : ∀ i j, i < j → j < L → G.Adj (v i) (v j) →
      j = i + 1 ∨ (i = 0 ∧ j = r + 1) := by
    intro i j hij hj hadj_ij
    by_cases hi0 : i = 0
    · subst hi0
      rw [hv0] at hadj_ij
      by_cases hj1 : j = 1
      · exact Or.inl hj1
      · by_cases hjr : j = r + 1
        · exact Or.inr ⟨rfl, hjr⟩
        · exfalso
          have hj_rng : 2 ≤ j ∧ j ≤ r := by omega
          have hvj : v j = (P.getVert (j - 1)).1 := by
            simp [v, show j ≠ 0 by omega, show j ≤ r + 1 by omega]
          have hm_vj : G.Adj m (v j) := hadj_ij
          by_cases hj2 : j = 2
          · subst hj2
            have hd_y : (G.induce (B \ {m})).dist (P.getVert 1) ⟨y, hy_diff⟩ = r - 1 := by
              have h1r := hP_dist 1 r (by omega) le_rfl
              have hPy : P.getVert r = ⟨y, hy_diff⟩ := by
                rw [hr_def]; exact P.getVert_length
              rwa [hPy] at h1r
            have hne_vy : v 2 ≠ y := fun h => by
              have : P.getVert 1 = ⟨y, hy_diff⟩ := Subtype.ext (hvj ▸ h)
              rw [this, SimpleGraph.dist_self] at hd_y
              omega
            have hnadj_vy : ¬ G.Adj (v 2) y := fun ha => by
              have h1 : (G.induce (B \ {m})).Adj (P.getVert 1) ⟨y, hy_diff⟩ := by
                change G.Adj (P.getVert 1).1 y
                rwa [← hvj]
              have h1' : (G.induce (B \ {m})).dist (P.getVert 1) ⟨y, hy_diff⟩ = 1 :=
                SimpleGraph.dist_eq_one_iff_adj.mpr h1
              omega
            have ht' : isTriple (v 2, y, m) :=
              ⟨hv_memB 2, hyB, hmB, hm_vj.symm, hmy, hne_vy, hnadj_vy⟩
            have hmem' : (v 2, y, m) ∈ cands :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩
            have hle := hmin (v 2, y, m) hmem'
            have hdx_m : avoidDist t = r := by
              simp only [avoidDist, ht, ↓reduceDIte]
              have hd := congr (congrArg (G.induce (B \ {m})).dist
                (Subtype.ext rfl :
                  (⟨t.1, memSdiff ht.1 (G.ne_of_adj ht.2.2.2.1)⟩ : ↑(B \ {m})) =
                    ⟨x, hx_diff⟩))
                (Subtype.ext rfl :
                  (⟨t.2.1, memSdiff ht.2.1 (G.ne_of_adj ht.2.2.2.2.1).symm⟩ : ↑(B \ {m})) =
                    ⟨y, hy_diff⟩)
              exact hd.trans (hP.symm.trans hr_def.symm)
            have hdx' : avoidDist (v 2, y, m) = r - 1 := by
              simp only [avoidDist, ht', ↓reduceDIte]
              have hd := congr (congrArg (G.induce (B \ {m})).dist
                (Subtype.ext hvj :
                  (⟨v 2, memSdiff ht'.1 (G.ne_of_adj ht'.2.2.2.1)⟩ : ↑(B \ {m})) =
                    P.getVert 1))
                (Subtype.ext rfl :
                  (⟨y, memSdiff ht'.2.1 (G.ne_of_adj ht'.2.2.2.2.1).symm⟩ : ↑(B \ {m})) =
                    ⟨y, hy_diff⟩)
              exact hd.trans hd_y
            omega
          · have hj3 : 3 ≤ j := by omega
            have hd_x : (G.induce (B \ {m})).dist ⟨x, hx_diff⟩ (P.getVert (j - 1)) = j - 1 := by
              have h0j := hP_dist 0 (j - 1) (Nat.zero_le _) (by omega)
              rw [Nat.sub_zero] at h0j
              exact (congrArg (fun z => (G.induce (B \ {m})).dist z (P.getVert (j - 1)))
                P.getVert_zero.symm).trans h0j
            have hne_xv : x ≠ v j := fun h => by
              have : (⟨x, hx_diff⟩ : ↑(B \ {m})) = P.getVert (j - 1) :=
                Subtype.ext (h.trans hvj)
              rw [← this, SimpleGraph.dist_self] at hd_x
              omega
            have hnadj_xv : ¬ G.Adj x (v j) := fun ha => by
              have h1 : (G.induce (B \ {m})).Adj ⟨x, hx_diff⟩ (P.getVert (j - 1)) := by
                change G.Adj x (P.getVert (j - 1)).1
                rwa [← hvj]
              have h1' : (G.induce (B \ {m})).dist ⟨x, hx_diff⟩ (P.getVert (j - 1)) = 1 :=
                SimpleGraph.dist_eq_one_iff_adj.mpr h1
              omega
            have ht' : isTriple (x, v j, m) :=
              ⟨hxB, hv_memB j, hmB, hxm, hm_vj, hne_xv, hnadj_xv⟩
            have hmem' : (x, v j, m) ∈ cands :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩
            have hle := hmin (x, v j, m) hmem'
            have hdx_m : avoidDist t = r := by
              simp only [avoidDist, ht, ↓reduceDIte]
              have hd := congr (congrArg (G.induce (B \ {m})).dist
                (Subtype.ext rfl :
                  (⟨t.1, memSdiff ht.1 (G.ne_of_adj ht.2.2.2.1)⟩ : ↑(B \ {m})) =
                    ⟨x, hx_diff⟩))
                (Subtype.ext rfl :
                  (⟨t.2.1, memSdiff ht.2.1 (G.ne_of_adj ht.2.2.2.2.1).symm⟩ : ↑(B \ {m})) =
                    ⟨y, hy_diff⟩)
              exact hd.trans (hP.symm.trans hr_def.symm)
            have hdx' : avoidDist (x, v j, m) = j - 1 := by
              simp only [avoidDist, ht', ↓reduceDIte]
              have hd := congr (congrArg (G.induce (B \ {m})).dist
                (Subtype.ext rfl :
                  (⟨x, memSdiff ht'.1 (G.ne_of_adj ht'.2.2.2.1)⟩ : ↑(B \ {m})) =
                    ⟨x, hx_diff⟩))
                (Subtype.ext hvj :
                  (⟨v j, memSdiff ht'.2.1 (G.ne_of_adj ht'.2.2.2.2.1).symm⟩ : ↑(B \ {m})) =
                    P.getVert (j - 1))
              exact hd.trans hd_x
            omega
    · by_cases hstep : j = i + 1
      · exact Or.inl hstep
      · exfalso
        have hvi : v i = (P.getVert (i - 1)).1 := by simp [v, hi0, show i ≤ r + 1 by omega]
        have hvj : v j = (P.getVert (j - 1)).1 := by
          simp [v, show j ≠ 0 by omega, show j ≤ r + 1 by omega]
        have h1 : (G.induce (B \ {m})).Adj (P.getVert (i - 1)) (P.getVert (j - 1)) := by
          change G.Adj (P.getVert (i - 1)).1 (P.getVert (j - 1)).1
          rwa [← hvi, ← hvj]
        have hd1 : (G.induce (B \ {m})).dist (P.getVert (i - 1)) (P.getVert (j - 1)) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr h1
        have hdj : (G.induce (B \ {m})).dist (P.getVert (i - 1)) (P.getVert (j - 1)) =
            (j - 1) - (i - 1) := hP_dist (i - 1) (j - 1) (by omega) (by omega)
        omega
  have hnadj_v : ∀ i j, i < j → j < L → i + 1 < j → ¬ (i = 0 ∧ j = r + 1) →
      ¬ G.Adj (v i) (v j) := by
    intro i j hij hj hgap hnot hadj_ij
    rcases hv_chordless i j hij hj hadj_ij with h1 | h2
    · omega
    · exact hnot h2
  have hL5 : 5 ≤ L := by omega
  have hf_end : 2 ≤ G.dist (v 0) (v (L - 2)) := by
    have hne_0_L2 : v 0 ≠ v (L - 2) := fun h => by
      have := hv_inj 0 (L - 2) (by omega) (by omega) h
      omega
    have hnadj_0_L2 : ¬ G.Adj (v 0) (v (L - 2)) :=
      hnadj_v 0 (L - 2) (by omega) (by omega) (by omega) (fun h => by omega)
    have h1 := hconn.one_lt_dist_of_ne_of_not_adj hne_0_L2 hnadj_0_L2
    omega
  let kSet := (Finset.Icc 1 (L - 2)).filter fun k =>
    G.dist (v 0) (v (k + 1)) ≤ G.dist (v 0) (v k)
  have hk_ne : kSet.Nonempty := by
    refine ⟨L - 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
    have hL1 : L - 2 + 1 = r + 1 := by omega
    have h1 : G.dist (v 0) (v (L - 2 + 1)) = 1 := by
      rw [hL1, hvr1, hv0]
      exact SimpleGraph.dist_eq_one_iff_adj.mpr hmy
    omega
  let k := kSet.min' hk_ne
  have hk_mem : k ∈ kSet := Finset.min'_mem kSet hk_ne
  rw [Finset.mem_filter, Finset.mem_Icc] at hk_mem
  have hk1 : 1 ≤ k := hk_mem.1.1
  have hkL2 : k ≤ L - 2 := hk_mem.1.2
  have hk_le : G.dist (v 0) (v (k + 1)) ≤ G.dist (v 0) (v k) := hk_mem.2
  have hk_min : ∀ j, j < k → j ∈ Finset.Icc 1 (L - 2) →
      G.dist (v 0) (v j) < G.dist (v 0) (v (j + 1)) := by
    intro j hj hmem
    by_contra hnot_lt
    have hj_in : j ∈ kSet := Finset.mem_filter.mpr ⟨hmem, Nat.le_of_not_lt hnot_lt⟩
    have := Finset.min'_le kSet j hj_in
    omega
  have hf_eq : ∀ i, i ≤ k → G.dist (v 0) (v i) = i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hi1 : G.dist (v 0) (v i) = i := ih (by omega)
      have hadj_i : G.Adj (v i) (v (i + 1)) := hadj_v i (by omega)
      have htri : G.dist (v 0) (v (i + 1)) ≤ G.dist (v 0) (v i) + 1 := by
        have := hconn.dist_triangle (u := v 0) (v := v i) (w := v (i + 1))
        have hd1 : G.dist (v i) (v (i + 1)) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_i
        omega
      by_cases hi0 : i = 0
      · subst hi0; rw [hv0, hv1, SimpleGraph.dist_eq_one_iff_adj.mpr hxm.symm]
      · have hlt := hk_min i (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        omega
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_eq1 : k = 1 := by omega
    have h2_mem : G.dist (v 0) (v 2) ≤ G.dist (v 0) (v 1) := by simpa [hk_eq1] using hk_le
    have hne02 : v 0 ≠ v 2 := fun h => by
      have := hv_inj 0 2 (by omega) (by omega) h
      omega
    have hnadj02 : ¬ G.Adj (v 0) (v 2) :=
      hnadj_v 0 2 (by omega) (by omega) (by omega) (fun h => by omega)
    have h12 := hconn.one_lt_dist_of_ne_of_not_adj hne02 hnadj02
    have hd01 : G.dist (v 0) (v 1) = 1 := by
      rw [hv0, hv1]
      exact SimpleGraph.dist_eq_one_iff_adj.mpr hxm.symm
    omega
  have hwalk_0k : (chainWalk v hadj_v 0 k (by omega)).length = G.dist (v 0) (v k) := by
    rw [chainWalk_length, hf_eq k le_rfl]
  have hf_kp1 : G.dist (v 0) (v (k + 1)) = k - 1 ∨ G.dist (v 0) (v (k + 1)) = k := by
    have hdk : G.dist (v 0) (v k) = k := hf_eq k le_rfl
    have hadj_k : G.Adj (v k) (v (k + 1)) := hadj_v k (by omega)
    rcases hadj_k.diff_dist_adj (u := v 0) with h | h | h <;> omega
  rcases hf_kp1 with hkm1 | hkeq
  · obtain ⟨Q, hQ⟩ := hconn.exists_walk_length_eq_dist (v 0) (v (k + 1))
    let Q' : G.Walk (v 0) (v k) := Q.concat (hadj_v k (by omega)).symm
    have hQ' : Q'.length = G.dist (v 0) (v k) := by
      rw [SimpleGraph.Walk.length_concat, hQ, hkm1, hf_eq k le_rfl]
      omega
    let W0k : G.Walk (v 0) (v k) :=
      (chainWalk v hadj_v 0 k (by omega)).copy rfl (congrArg v (Nat.zero_add k))
    have hW0k : W0k.length = G.dist (v 0) (v k) := by
      rw [SimpleGraph.Walk.length_copy, hwalk_0k]
    have hsep1 := sepEdges_eq_edges_of_shortest_of_eq G hconn hEq W0k hW0k
    have hsep2 := sepEdges_eq_edges_of_shortest_of_eq G hconn hEq Q' hQ'
    have he_mem : s(v (k + 1), v k) ∈ sepEdges G (v 0) (v k) := by
      rw [hsep2]
      simp [Q']
    rw [hsep1, List.mem_toFinset] at he_mem
    dsimp only [W0k] at he_mem
    rw [SimpleGraph.Walk.edges_copy] at he_mem
    obtain ⟨i, hi1, hi2, heq⟩ := mem_edges_chainWalk v hadj_v 0 k (by omega) he_mem
    rw [Nat.zero_add] at hi2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h2, _⟩
    · have := hv_inj (k + 1) i (by omega) (by omega) h1
      omega
    · have := hv_inj (k + 1) (i + 1) (by omega) (by omega) h2
      omega
  · have hwalk_sub_dist : ∀ a b : ℕ, a ≤ b → b ≤ k →
        G.dist (v a) (v b) = b - a := by
      intro a b hab hb
      have hsub := chainWalk_isSubwalk v hadj_v (a := 0) (k := k) (a' := a) (k' := b - a)
        (Nat.zero_le a) (by omega) (by omega)
      have h0k_cw : (chainWalk v hadj_v 0 k (by omega)).length = G.dist (v 0) (v (0 + k)) := by
        rw [chainWalk_length, Nat.zero_add, hf_eq k le_rfl]
      have hl := SimpleGraph.length_eq_dist_of_subwalk h0k_cw hsub
      rw [chainWalk_length] at hl
      have heq : v (a + (b - a)) = v b := congrArg v (by omega)
      rw [heq] at hl
      exact hl.symm
    have hg_le : ∀ i, i ≤ k + 1 → G.dist (v i) (v (k + 1)) ≤ k + 1 - i := by
      intro i hi
      let w := chainWalk v hadj_v i (k + 1 - i) (by omega)
      have hw : w.length = k + 1 - i := chainWalk_length _ _ _ _ _
      have heq_ik : i + (k + 1 - i) = k + 1 := by omega
      have hdl := SimpleGraph.dist_le (w.copy rfl (congrArg v heq_ik))
      rw [SimpleGraph.Walk.length_copy] at hdl
      exact hdl.trans hw.le
    have hg_km1 : G.dist (v (k - 1)) (v (k + 1)) = 2 := by
      have hne : v (k - 1) ≠ v (k + 1) := fun h => by
        have := hv_inj (k - 1) (k + 1) (by omega) (by omega) h
        omega
      have hnadj : ¬ G.Adj (v (k - 1)) (v (k + 1)) :=
        hnadj_v (k - 1) (k + 1) (by omega) (by omega) (by omega) (fun h => by omega)
      have h1 := hconn.one_lt_dist_of_ne_of_not_adj hne hnadj
      have h2 := hg_le (k - 1) (by omega)
      omega
    have hg1_rng : k - 1 ≤ G.dist (v 1) (v (k + 1)) ∧ G.dist (v 1) (v (k + 1)) ≤ k := by
      refine ⟨?_, hg_le 1 (by omega)⟩
      have htri := hconn.dist_triangle (u := v 0) (v := v 1) (w := v (k + 1))
      have hd01 : G.dist (v 0) (v 1) = 1 := by
        rw [hv0, hv1]; exact SimpleGraph.dist_eq_one_iff_adj.mpr hxm.symm
      omega
    have hs_ex : ∃ s : ℕ, s ≤ k - 2 ∧
        G.dist (v (s + 1)) (v (k + 1)) = k - s ∧
        (G.dist (v s) (v (k + 1)) = k - s ∨ G.dist (v s) (v (k + 1)) = k - s - 1) := by
      by_cases hg1_eq : G.dist (v 1) (v (k + 1)) = k
      · refine ⟨0, Nat.zero_le _, ?_, Or.inl ?_⟩
        · simpa using hg1_eq
        · simpa using hkeq
      · have hg1_lt : G.dist (v 1) (v (k + 1)) = k - 1 := by omega
        have hk3 : 3 ≤ k := by
          by_contra hlt
          have hk_eq2 : k = 2 := by omega
          rw [hk_eq2] at hg1_lt
          have h13 : G.Adj (v 1) (v 3) := SimpleGraph.dist_eq_one_iff_adj.mp hg1_lt
          exact hnadj_v 1 3 (by omega) (by omega) (by omega) (fun h => by omega) h13
        let sSet := Finset.Icc 1 (k - 2) |>.filter fun j =>
          G.dist (v j) (v (k + 1)) < k + 1 - j
        have hs_ne : sSet.Nonempty := by
          refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩⟩
          omega
        let s := sSet.max' hs_ne
        have hs_mem : s ∈ sSet := Finset.max'_mem sSet hs_ne
        rw [Finset.mem_filter, Finset.mem_Icc] at hs_mem
        have hs1 : 1 ≤ s := hs_mem.1.1
        have hsk2 : s ≤ k - 2 := hs_mem.1.2
        have hs_lt : G.dist (v s) (v (k + 1)) < k + 1 - s := hs_mem.2
        have hsp1_eq : G.dist (v (s + 1)) (v (k + 1)) = k - s := by
          have hle := hg_le (s + 1) (by omega)
          have hge : k - s ≤ G.dist (v (s + 1)) (v (k + 1)) := by
            by_cases hsp1 : s + 1 = k - 1
            · rw [hsp1, hg_km1]; omega
            · by_contra hlt_ge
              have hmem_sp1 : s + 1 ∈ sSet := by
                rw [Finset.mem_filter, Finset.mem_Icc]
                refine ⟨⟨by omega, by omega⟩, by omega⟩
              have := Finset.le_max' sSet (s + 1) hmem_sp1
              omega
          omega
        have hadj_s : G.Adj (v s) (v (s + 1)) := hadj_v s (by omega)
        have htri := hconn.dist_triangle (u := v (s + 1)) (v := v s) (w := v (k + 1))
        have hds : G.dist (v (s + 1)) (v s) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj_s.symm
        refine ⟨s, hsk2, hsp1_eq, by omega⟩
    obtain ⟨s, hsk2, hsp1_eq, hgs⟩ := hs_ex
    have heq_sp1 : s + 1 + (k - s) = k + 1 := by omega
    let W_sp1 : G.Walk (v (s + 1)) (v (k + 1)) :=
      (chainWalk v hadj_v (s + 1) (k - s) (by omega)).copy rfl (congrArg v heq_sp1)
    have hW_sp1 : W_sp1.length = G.dist (v (s + 1)) (v (k + 1)) := by
      rw [SimpleGraph.Walk.length_copy, chainWalk_length, hsp1_eq]
    have hsep_W := sepEdges_eq_edges_of_shortest_of_eq G hconn hEq W_sp1 hW_sp1
    rcases hgs with hgs_eq | hgs_m1
    · obtain ⟨Qs, hQs⟩ := hconn.exists_walk_length_eq_dist (v s) (v (k + 1))
      have hf_start : G.dist (v (s + 1)) (v s) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (hadj_v s (by omega)).symm
      have hf_lt : G.dist (v (s + 1)) (v s) < G.dist (v (s + 1)) (v (k + 1)) := by
        rw [hf_start, hsp1_eq]
        omega
      obtain ⟨u, w, huw, hu_sup, hw_sup, he_Qs, hlt_u, hdk1_w⟩ :=
        walk_exists_adj_inc (fun z => G.dist (v (s + 1)) z) Qs hQs hf_lt
      have he_sep : s(u, w) ∈ sepEdges G (v (s + 1)) (v (k + 1)) := by
        rw [mem_sepEdges_mk_iff G huw]
        exact Or.inl ⟨hlt_u, hdk1_w⟩
      rw [hsep_W, List.mem_toFinset] at he_sep
      have he_cw : s(u, w) ∈ (chainWalk v hadj_v (s + 1) (k - s) (by omega)).edges := by
        simpa [W_sp1] using he_sep
      obtain ⟨i, hi1, hi2, he_eq⟩ :=
        mem_edges_chainWalk v hadj_v (s + 1) (k - s) (by omega) he_cw
      have hit_not : ∀ z, z ∈ Qs.support → ∀ j, s + 1 ≤ j → j ≤ k → z ≠ v j := by
        intro z hz j hj1 hj2 rfl
        have hlen1 := SimpleGraph.length_eq_dist_of_subwalk hQs (Qs.isSubwalk_takeUntil hz)
        have hlen2 := SimpleGraph.length_eq_dist_of_subwalk hQs (Qs.isSubwalk_dropUntil hz)
        have hsum : (Qs.takeUntil (v j) hz).length + (Qs.dropUntil (v j) hz).length =
            k - s := by
          rw [← SimpleGraph.Walk.length_append, Qs.take_spec hz, hQs, hgs_eq]
        have hsj := hwalk_sub_dist s j (by omega) hj2
        have hsp1_j := hwalk_sub_dist (s + 1) j hj1 hj2
        have htri := hconn.dist_triangle (u := v (s + 1)) (v := v j) (w := v (k + 1))
        omega
      rw [Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hit_not (v i) hu_sup i hi1 (by omega) rfl
      · exact hit_not (v i) hw_sup i hi1 (by omega) rfl
    · obtain ⟨Rs, hRs⟩ := hconn.exists_walk_length_eq_dist (v s) (v (k + 1))
      let Rs' : G.Walk (v (s + 1)) (v (k + 1)) :=
        SimpleGraph.Walk.cons (hadj_v s (by omega)).symm Rs
      have hRs' : Rs'.length = G.dist (v (s + 1)) (v (k + 1)) := by
        rw [SimpleGraph.Walk.length_cons, hRs, hgs_m1, hsp1_eq]
        omega
      have hsep_R := sepEdges_eq_edges_of_shortest_of_eq G hconn hEq Rs' hRs'
      have he_mem : s(v (s + 1), v s) ∈ sepEdges G (v (s + 1)) (v (k + 1)) := by
        rw [hsep_R]
        simp [Rs']
      rw [hsep_W, List.mem_toFinset] at he_mem
      have he_cw : s(v (s + 1), v s) ∈
          (chainWalk v hadj_v (s + 1) (k - s) (by omega)).edges := by
        simpa [W_sp1] using he_mem
      obtain ⟨i, hi1, hi2, he_eq⟩ :=
        mem_edges_chainWalk v hadj_v (s + 1) (k - s) (by omega) he_cw
      rw [Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨_, hvs⟩ | ⟨_, hvs⟩
      · have := hv_inj s (i + 1) (by omega) (by omega) hvs
        omega
      · have := hv_inj s i (by omega) (by omega) hvs
        omega

private theorem nonseparable_clique_of_isAcyclic {V : Type*} (G : SimpleGraph V)
    (hacyc : G.IsAcyclic) (B : Set V) (hB : IsNonseparableVertexSet G B) :
    ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hx, y, hy, m, hm, hxm, hmy, hxy, hnxy⟩ :=
    exists_dist_two_in_nonseparable G hB hnot
  have hxm_ne : x ≠ m := G.ne_of_adj hxm
  have hym_ne : y ≠ m := (G.ne_of_adj hmy).symm
  have hx_diff : x ∈ B \ {m} := memSdiff hx hxm_ne
  have hy_diff : y ∈ B \ {m} := memSdiff hy hym_ne
  have hconn_m : (G.induce (B \ {m})).Connected := hB.2 m hm ⟨x, hx, hxm_ne⟩
  obtain ⟨p, hp_path, _⟩ := hconn_m.exists_path_of_dist ⟨x, hx_diff⟩ ⟨y, hy_diff⟩
  let q := p.map (SimpleGraph.Embedding.induce (G := G) (B \ {m})).toHom
  have hq_path : q.IsPath := hp_path.map (SimpleGraph.Embedding.induce (G := G) _).injective
  have hm_not : m ∉ q.support := by
    intro hm_in
    dsimp only [q] at hm_in
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hm_in
    rcases hm_in with ⟨w, _, hwm⟩
    exact w.2.2 hwm
  have hq_pos : 1 ≤ q.length := by
    rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero, ne_eq, SimpleGraph.Walk.length_eq_zero_iff]
    intro h
    exact hxy (hq_path.nil_iff_eq.mp h)
  have hqm_x : G.Adj m ((SimpleGraph.Embedding.induce (G := G) (B \ {m})).toHom ⟨x, hx_diff⟩) :=
    hxm.symm
  have hqm_y : G.Adj ((SimpleGraph.Embedding.induce (G := G) (B \ {m})).toHom ⟨y, hy_diff⟩) m :=
    hmy.symm
  let c : G.Walk m m := SimpleGraph.Walk.cons hqm_x (q.concat hqm_y)
  have hc_cyc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · simp only [c, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.tail_cons,
        SimpleGraph.Walk.isPath_copy]
      exact hq_path.concat hm_not hqm_y
    · simp only [c, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat]
      omega
  exact hacyc c hc_cyc

end SzegedWienerHelpers

/-- **Klavžar–Rajapakse–Gutman Szeged–Wiener theorem.** Let $G$ be a finite connected simple
graph on the vertex set $\{0, \dots, n - 1\}$, so that $n \ge 1$, with path distance $d$. For an
edge $uv$ let $n_u(uv)$ be the number of vertices $w$ with $d(w, u) < d(w, v)$, so that vertices
at equal distance from $u$ and $v$ are counted in neither $n_u(uv)$ nor $n_v(uv)$. Then the
Szeged index $\operatorname{Sz}(G) = \sum_{uv \in E(G)} n_u(uv)\, n_v(uv)$ and the Wiener index
$W(G) = \sum_{\{x, y\}} d(x, y)$, the sum over unordered pairs of distinct vertices, satisfy
$\operatorname{Sz}(G) \ge W(G)$, with equality if and only if every block of $G$ is a complete
graph.

Source: M. Knor, R. Škrekovski and A. Tepeh, *Mathematical aspects of Wiener index*, Ars
Mathematica Contemporanea 11 (2016) 327–352, https://doi.org/10.26493/1855-3974.795.ebf
(Section 11, p. 345), crediting the inequality to S. Klavžar, A. Rajapakse and I. Gutman (1996)
and the characterization of equality to A. A. Dobrynin and I. Gutman (1995). -/
public theorem wienerIndex_le_szegedIndexOfGraph (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.Connected) :
    wienerIndex G Finset.univ ≤ szegedIndexOfGraph G ∧
      (szegedIndexOfGraph G = wienerIndex G Finset.univ ↔
        ∀ B : Set (Fin n), IsBlockVertexSet G B →
          ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) := by
  refine ⟨wienerIndex_le_szegedIndexOfGraph_aux G hG, ?_⟩
  refine ⟨fun hEq B hB => nonseparable_clique_of_eq G hG hEq B hB.1,
    fun hclique => szeged_eq_wiener_of_clique_blocks G hG hclique⟩

/-- **Szeged and Wiener indices agree on trees.** For every tree $T$ on the vertex set
$\{0, \dots, n - 1\}$, the Szeged index $\operatorname{Sz}(T)$ equals the Wiener index $W(T)$.

Source: M. Knor, R. Škrekovski and A. Tepeh, *Mathematical aspects of Wiener index*, Ars
Mathematica Contemporanea 11 (2016) 327–352, https://doi.org/10.26493/1855-3974.795.ebf
(Section 2, p. 329). -/
public theorem szegedIndexOfGraph_eq_wienerIndex_of_isTree (n : ℕ)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    szegedIndexOfGraph T = wienerIndex T Finset.univ := by
  exact (wienerIndex_le_szegedIndexOfGraph n T hT.connected).2.mpr fun B hB =>
    nonseparable_clique_of_isAcyclic T hT.isAcyclic B hB.1

end WantedExt.Chemistry.ChemicalGraphTheory
