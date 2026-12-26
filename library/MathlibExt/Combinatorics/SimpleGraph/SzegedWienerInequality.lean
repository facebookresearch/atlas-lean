/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import MathlibExt.Combinatorics.SimpleGraph.BlockGraph
public import MathlibExt.Combinatorics.SimpleGraph.BlockGraphMetric

import Mathlib.Tactic.Linarith

/-!
# Klavžar–Rajapakse–Gutman Szeged–Wiener theorem

For every finite connected simple graph `G`, the Szeged index is at least the Wiener index, with
equality if and only if every block of `G` is a clique (`SimpleGraph.BlockMetric.CliqueBlocks`). In
particular, the two indices coincide on every finite tree.
-/

@[expose] public section

namespace SimpleGraph

/-- **Szeged closer-vertex count.** Given vertices `a` and `b` of a simple graph `G`,
`closerVertexCount G a b` is the number of vertices strictly closer to `a` than to `b` in the
shortest-path distance of `G`. -/
noncomputable def closerVertexCount {V : Type*} (G : SimpleGraph V) (a b : V) : ℕ :=
  Nat.card { w : V // G.dist w a < G.dist w b }

/-- **Szeged index of a finite graph.** The sum over all edges `uv ∈ E(G)` of the product
$n_u(uv)\, n_v(uv)$ of closer-vertex counts.

Source: M. Knor, R. Škrekovski and A. Tepeh, *Mathematical aspects of Wiener index*, Ars
Mathematica Contemporanea 11 (2016) 327–352, https://doi.org/10.26493/1855-3974.795.ebf
(Section 11, p. 345). -/
noncomputable def szegedIndex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  ∑ e ∈ G.edgeFinset,
    e.lift ⟨fun a b => closerVertexCount G a b * closerVertexCount G b a,
      fun _ _ => Nat.mul_comm _ _⟩

/-- **Wiener index of a finite graph.** The sum over all unordered pairs of distinct vertices
$\{x, y\}$ of their shortest-path distance $d(x, y)$.

Source: M. Knor, R. Škrekovski and A. Tepeh, *Mathematical aspects of Wiener index*, Ars
Mathematica Contemporanea 11 (2016) 327–352, https://doi.org/10.26493/1855-3974.795.ebf
(Section 2, p. 329). -/
noncomputable def wienerIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ p : Sym2 V, p.lift ⟨G.dist, fun _ _ => G.dist_comm⟩

/-- **Nonseparable induced connectedness equivalence.** A vertex set `B` satisfies
`SimpleGraph.BlockMetric.NoCut G B` if and only if `G.induce B` is connected (so `B` is nonempty)
and removing any vertex from `B` with another vertex remaining keeps the induced subgraph connected.
-/
public theorem noCut_iff_connected_induce {V : Type*} {G : SimpleGraph V} {B : Set V} :
    BlockMetric.NoCut G B ↔
      (G.induce B).Connected ∧
        ∀ x ∈ B, (∃ y ∈ B, y ≠ x) → (G.induce (B \ {x})).Connected := by
  constructor
  · rintro ⟨hne, hpre, hcut⟩
    refine ⟨{ preconnected := hpre, nonempty := hne.to_subtype },
      fun x _ ⟨y, hy, hyx⟩ => ?_⟩
    exact { preconnected := hcut x, nonempty := ⟨⟨y, hy, hyx⟩⟩ }
  · rintro ⟨hconn, hcut⟩
    refine ⟨by obtain ⟨x, hx⟩ := hconn.nonempty; exact ⟨x, hx⟩, hconn.preconnected, ?_⟩
    · intro z
      by_cases hz : z ∈ B
      · by_cases hex : ∃ y ∈ B, y ≠ z
        · exact (hcut z hz hex).preconnected
        · push Not at hex
          intro a b
          exfalso
          exact a.2.2 (hex a.1 a.2.1)
      · intro a b
        obtain ⟨p⟩ := hconn ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩
        exact ⟨p.map
          ({ toFun := fun w => ⟨w.1, w.2, fun h => hz (h ▸ w.2)⟩
             map_rel' := fun h => h } : G.induce B →g G.induce (B \ {z}))⟩

/-- **Block-set equivalence.** The maximal no-cut vertex sets (`Maximal (BlockMetric.NoCut G)`)
coincide with `SimpleGraph.IsBlockSet G`. -/
public theorem isBlockSet_iff_maximal_noCut {V : Type*} {G : SimpleGraph V} {B : Set V} :
    G.IsBlockSet B ↔ Maximal (BlockMetric.NoCut G) B := by
  have hpred : (fun S : Set V =>
      S.Nonempty ∧ ∀ D : Set V, D.Subsingleton → (G.induce (S \ D)).Preconnected) =
      BlockMetric.NoCut G := by
    funext S
    apply propext
    constructor
    · rintro ⟨hne, hD⟩
      refine ⟨hne, ?_, fun z => hD {z} Set.subsingleton_singleton⟩
      have h0 := hD ∅ Set.subsingleton_empty
      rwa [Set.sdiff_empty] at h0
    · rintro ⟨hne, hpre, hcut⟩
      refine ⟨hne, fun D hD => ?_⟩
      rcases hD.eq_empty_or_singleton with rfl | ⟨z, rfl⟩
      · rwa [Set.sdiff_empty]
      · exact hcut z
  simp only [IsBlockSet, hpred]

/-- **Clique-blocks equivalence.** Every `NoCut`-maximal block is a clique if and only if every
`SimpleGraph.IsBlockSet` block is a clique. -/
public theorem cliqueBlocks_iff_forall_isBlockSet_isClique {V : Type*} {G : SimpleGraph V} :
    BlockMetric.CliqueBlocks G ↔ ∀ B : Set V, G.IsBlockSet B → G.IsClique B :=
  ⟨fun h B hB => h B (isBlockSet_iff_maximal_noCut.mp hB),
   fun h B hB => h B (isBlockSet_iff_maximal_noCut.mpr hB)⟩

section SzegedWienerHelpers

open Classical in
private noncomputable def sepEdges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e =>
    ∃ a b : V, e = s(a, b) ∧ G.dist u a < G.dist u b ∧ G.dist v b < G.dist v a

private theorem sepEdges_comm {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : sepEdges G u v = sepEdges G v u := by
  ext e
  simp only [sepEdges, Finset.mem_filter]
  refine ⟨fun ⟨he, a, b, hab, hu, hv⟩ => ⟨he, b, a, hab.trans (Sym2.eq_swap), hv, hu⟩,
    fun ⟨he, a, b, hab, hv, hu⟩ => ⟨he, b, a, hab.trans (Sym2.eq_swap), hu, hv⟩⟩

private noncomputable def sepEdgesSym2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V) : Finset (Sym2 V) :=
  p.lift ⟨sepEdges G, sepEdges_comm G⟩

private theorem mem_sepEdges_mk_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b u v : V} (hadj : G.Adj a b) :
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

private theorem szegedIndex_eq_sum_sepEdgesSym2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    szegedIndex G = ∑ p : Sym2 V, (sepEdgesSym2 G p).card := by
  classical
  have hrhs_swap :
      (∑ p : Sym2 V, (sepEdgesSym2 G p).card) =
      ∑ e ∈ G.edgeFinset, ∑ p : Sym2 V, if e ∈ sepEdgesSym2 G p then 1 else 0 := by
    have hcard : ∀ p : Sym2 V,
        (sepEdgesSym2 G p).card =
          ∑ e ∈ G.edgeFinset, if e ∈ sepEdgesSym2 G p then 1 else 0 := by
      intro p
      induction p using Sym2.ind with
      | _ u v =>
        rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one]
        simp only [sepEdgesSym2, Sym2.lift_mk]
        congr 1
        symm
        exact Finset.inter_eq_right.mpr fun e h =>
          (Finset.mem_filter.mp (show e ∈ G.edgeFinset.filter _ from h)).1
    simp_rw [hcard]
    exact Finset.sum_comm
  have hterm : ∀ a b : V, G.Adj a b →
      (∑ p : Sym2 V, if s(a, b) ∈ sepEdgesSym2 G p then 1 else 0) =
      closerVertexCount G a b * closerVertexCount G b a := by
    intro a b hadj
    let A : Finset V := Finset.univ.filter fun w => G.dist w a < G.dist w b
    let B : Finset V := Finset.univ.filter fun w => G.dist w b < G.dist w a
    have hA : closerVertexCount G a b = A.card := by
      unfold closerVertexCount
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hB : closerVertexCount G b a = B.card := by
      unfold closerVertexCount
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro w hwA hwB
      rw [Finset.mem_filter] at hwA hwB
      exact lt_asymm hwA.2 hwB.2
    rw [hA, hB, ← Finset.card_product]
    have hcard_rhs :
        (∑ p : Sym2 V, if s(a, b) ∈ sepEdgesSym2 G p then 1 else 0) =
        (Finset.univ.filter fun p : Sym2 V => s(a, b) ∈ sepEdgesSym2 G p).card := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hcard_rhs]
    refine (Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [sepEdgesSym2, Sym2.lift_mk, mem_sepEdges_mk_iff G hadj]
      exact Or.inl
        ⟨by simpa only [dist_comm (u := a) (v := p.1)] using hp.1.2,
         by simpa only [dist_comm (u := b) (v := p.2)] using hp.2.2⟩
    · intro p₁ hp₁ p₂ hp₂ h
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp₁ hp₂
      have hp1A : p₁.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁.1.2⟩
      have hp1B : p₁.2 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁.2.2⟩
      have hp2A : p₂.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂.1.2⟩
      have hp2B : p₂.2 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂.2.2⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        exact Finset.disjoint_left.mp hdisj hp1A (h1 ▸ hp2B)
    · intro q hq
      rw [Finset.mem_filter] at hq
      induction q using Sym2.ind with
      | _ u v =>
        simp only [sepEdgesSym2, Sym2.lift_mk, mem_sepEdges_mk_iff G hadj] at hq
        rcases hq.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨(u, v), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa only [dist_comm (u := u) (v := a)] using h1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa only [dist_comm (u := v) (v := b)] using h2⟩⟩, rfl⟩
        · refine ⟨(v, u), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa only [dist_comm (u := v) (v := a)] using h2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa only [dist_comm (u := u) (v := b)] using h1⟩⟩, Sym2.eq_swap⟩
  rw [hrhs_swap, szegedIndex]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := G.mem_edgeFinset.mp he
    exact (hterm a b hadj).symm

private theorem dist_eq_add_one_of_shortest_walk_cons {V : Type*} {G : SimpleGraph V}
    {u w v z : V} {hadj : G.Adj u w} {q : G.Walk w v}
    (hp : (Walk.cons hadj q).length = G.dist u v) (hz : z ∈ q.support) :
    G.dist u z = G.dist w z + 1 := by
  classical
  have hq1_sub : (Walk.cons hadj (q.takeUntil z hz)).IsSubwalk (Walk.cons hadj q) := by
    refine ⟨.nil, q.dropUntil z hz, ?_⟩
    simp [Walk.cons_append]
  have hq2_sub : (q.takeUntil z hz).IsSubwalk (Walk.cons hadj q) :=
    (q.isSubwalk_takeUntil hz).cons hadj
  have hl1 := length_eq_dist_of_subwalk hp hq1_sub
  have hl2 := length_eq_dist_of_subwalk hp hq2_sub
  rw [Walk.length_cons] at hl1
  omega

private theorem mem_sepEdges_of_mem_shortest_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ {u v : V} (p : G.Walk u v), p.length = G.dist u v →
      ∀ {e : Sym2 V}, e ∈ p.edges → e ∈ sepEdges G u v
  | _, _, .nil, _, _, he => by simp at he
  | u, v, .cons (v := w) hadj q, hp, e, he => by
    have hq_sub : q.IsSubwalk (Walk.cons hadj q) := Walk.isSubwalk_cons q hadj
    have hq_len : q.length = G.dist w v := length_eq_dist_of_subwalk hp hq_sub
    rcases (by rw [Walk.edges_cons, List.mem_cons] at he; exact he) with rfl | heq
    · rw [mem_sepEdges_mk_iff G hadj]
      refine Or.inl ⟨?_, ?_⟩
      · rw [dist_self]
        exact (dist_eq_one_iff_adj.mpr hadj).symm ▸ Nat.one_pos
      · have hduv : G.dist u v = G.dist w v + 1 := by
          rw [← hp, Walk.length_cons, hq_len]
        rw [dist_comm (u := v) (v := w), dist_comm (u := v) (v := u)]
        omega
    · have ih_e := mem_sepEdges_of_mem_shortest_edges G q hq_len heq
      simp only [sepEdges, Finset.mem_filter] at ih_e
      rcases ih_e with ⟨hmem, a, b, rfl, _, hvb⟩
      have ha_adj_b : G.Adj a b := G.mem_edgeFinset.mp hmem
      have ha_sup : a ∈ q.support := Walk.fst_mem_support_of_mem_edges q heq
      have hb_sup : b ∈ q.support := Walk.snd_mem_support_of_mem_edges q heq
      have hda := dist_eq_add_one_of_shortest_walk_cons hp ha_sup
      have hdb := dist_eq_add_one_of_shortest_walk_cons hp hb_sup
      rw [mem_sepEdges_mk_iff G ha_adj_b]
      exact Or.inl ⟨by omega, hvb⟩

private theorem card_edges_toFinset_of_shortest {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) :
    p.edges.toFinset.card = G.dist u v := by
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  rw [List.toFinset_card_of_nodup hpath.edges_nodup, Walk.length_edges, hp]

private theorem dist_le_card_sepEdges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (u v : V) : G.dist u v ≤ (sepEdges G u v).card := by
  classical
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  rw [← card_edges_toFinset_of_shortest p hp]
  refine Finset.card_le_card fun e he => ?_
  rw [List.mem_toFinset] at he
  exact mem_sepEdges_of_mem_shortest_edges G p hp he

private theorem wienerIndex_le_szegedIndex_aux {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    wienerIndex G ≤ szegedIndex G := by
  rw [wienerIndex, szegedIndex_eq_sum_sepEdgesSym2]
  refine Finset.sum_le_sum fun p _ => ?_
  induction p using Sym2.ind with
  | _ u v => exact dist_le_card_sepEdges G hG u v

private theorem sepEdges_eq_edges_of_shortest_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hEq : szegedIndex G = wienerIndex G) {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) :
    sepEdges G u v = p.edges.toFinset := by
  have hle : ∀ p : Sym2 V,
      p.lift ⟨G.dist, fun _ _ => G.dist_comm⟩ ≤ (sepEdgesSym2 G p).card := by
    intro p
    induction p using Sym2.ind with
    | _ a b => exact dist_le_card_sepEdges G hG a b
  have hsum :
      ∑ p : Sym2 V, (sepEdgesSym2 G p).card =
      ∑ p : Sym2 V, p.lift ⟨G.dist, fun _ _ => G.dist_comm⟩ := by
    rw [← szegedIndex_eq_sum_sepEdgesSym2, ← wienerIndex, hEq]
  have hcard_eq : (sepEdges G u v).card = G.dist u v := by
    have hpt := (Finset.sum_eq_sum_iff_of_le fun q _ => hle q).mp hsum.symm
      s(u, v) (Finset.mem_univ _)
    simpa [sepEdgesSym2] using hpt.symm
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro e he
    rw [List.mem_toFinset] at he
    exact mem_sepEdges_of_mem_shortest_edges G p hp he
  · rw [card_edges_toFinset_of_shortest p hp, hcard_eq]

private theorem cycle_noCut {V : Type*} (G : SimpleGraph V) {v : V} (c : G.Walk v v)
    (hc : c.IsCycle) : BlockMetric.NoCut G { w : V | w ∈ c.support } := by
  classical
  let S : Set V := { w : V | w ∈ c.support }
  refine ⟨⟨v, c.start_mem_support⟩, ?_, ?_⟩
  · intro a b
    have reach_root (w : ↥S) : (G.induce S).Reachable ⟨v, c.start_mem_support⟩ w :=
      ⟨(c.takeUntil w.1 w.2).induce S fun z hz => c.support_takeUntil_subset_support w.2 hz⟩
    exact (reach_root a).symm.trans (reach_root b)
  · intro x a b
    by_cases hx : x ∈ S
    · let c' := c.rotate x hx
      have hc'_cyc : c'.IsCycle := hc.rotate hx
      have hlen : 3 ≤ c'.length := hc'_cyc.three_le_length
      have hne_nil : ¬ c'.Nil := hc'_cyc.not_nil
      have htail_not_nil : ¬ c'.tail.Nil := by
        rw [Walk.not_nil_iff_lt_length, Walk.length_tail]
        omega
      let p := c'.tail.dropLast
      have hp_sub : p.IsSubwalk c'.tail := c'.tail.isSubwalk_rfl.dropLast
      have hc'_tail_path : c'.tail.IsPath := hc'_cyc.isPath_tail
      have hx_not_p : x ∉ p.support := by
        have hnodup := hc'_tail_path.support_nodup
        rw [← c'.tail.support_dropLast_concat htail_not_nil] at hnodup
        exact List.disjoint_right.mp (List.nodup_append'.mp hnodup).2.2 (by simp)
      have hp_sup : ∀ z ∈ p.support, z ∈ S \ {x} := by
        intro z hz
        have hz_tail : z ∈ c'.tail.support := hp_sub.support_subset hz
        have hz_c' : z ∈ c'.support :=
          (c'.cons_support_tail hne_nil) ▸ List.mem_cons_of_mem _ hz_tail
        have hz_c : z ∈ c.support := (c.mem_support_rotate_iff x hx).mp hz_c'
        have hzx : z ≠ x := fun h => hx_not_p (h ▸ hz)
        exact ⟨hz_c, hzx⟩
      have hmem_p : ∀ w : ↥(S \ {x}), w.1 ∈ p.support := by
        intro w
        have hw_c' : w.1 ∈ c'.support := (c.mem_support_rotate_iff x hx).mpr w.2.1
        have hw_tail : w.1 ∈ c'.tail.support := by
          rw [← c'.cons_support_tail hne_nil, List.mem_cons] at hw_c'
          exact hw_c'.resolve_left w.2.2
        have hw_concat : w.1 ∈ p.support ++ [x] := by
          simpa [p, c'.tail.support_dropLast_concat htail_not_nil] using hw_tail
        exact (List.mem_append.mp hw_concat).resolve_right (List.mem_singleton.not.mpr w.2.2)
      have reach_root (w : ↥(S \ {x})) :
          (G.induce (S \ {x})).Reachable ⟨c'.snd, hp_sup _ p.start_mem_support⟩ w :=
        ⟨(p.takeUntil w.1 (hmem_p w)).induce (S \ {x}) fun z hz =>
          hp_sup z (p.support_takeUntil_subset_support (hmem_p w) hz)⟩
      exact (reach_root a).symm.trans (reach_root b)
    · have reach_root (w : ↥(S \ {x})) :
          (G.induce (S \ {x})).Reachable
            ⟨v, c.start_mem_support, fun h => hx (h ▸ c.start_mem_support)⟩ w :=
        ⟨(c.takeUntil w.1 w.2.1).induce (S \ {x}) fun z hz =>
          ⟨c.support_takeUntil_subset_support w.2.1 hz,
           fun h => hx (h ▸ c.support_takeUntil_subset_support w.2.1 hz)⟩⟩
      exact (reach_root a).symm.trans (reach_root b)

private theorem disj_shortest_walks_of_mem_sepEdges {V : Type*} {G : SimpleGraph V}
    {x y u v : V} (hconn : G.Connected)
    (hx : G.dist x u < G.dist x v) (hy : G.dist y v < G.dist y u)
    (A : G.Walk x u) (hA : A.length = G.dist x u)
    (B : G.Walk y v) (hB : B.length = G.dist y v) :
    ∀ w : V, ¬ (w ∈ A.support ∧ w ∈ B.support) := by
  classical
  rintro w ⟨hwA, hwB⟩
  have hAx := length_eq_dist_of_subwalk hA (A.isSubwalk_takeUntil hwA)
  have hAu := length_eq_dist_of_subwalk hA (A.isSubwalk_dropUntil hwA)
  have hBy := length_eq_dist_of_subwalk hB (B.isSubwalk_takeUntil hwB)
  have hBv := length_eq_dist_of_subwalk hB (B.isSubwalk_dropUntil hwB)
  have hlenA : (A.takeUntil w hwA).length + (A.dropUntil w hwA).length = G.dist x u := by
    rw [← Walk.length_append, A.take_spec hwA, hA]
  have hlenB : (B.takeUntil w hwB).length + (B.dropUntil w hwB).length = G.dist y v := by
    rw [← Walk.length_append, B.take_spec hwB, hB]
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
    rw [Walk.support_nil, List.mem_singleton] at hz
    refine ⟨z, hz ▸ Walk.start_mem_support _, hzS, fun w hw hne => ?_⟩
    have hw_sup : w ∈ (Walk.nil (G := G)).support :=
      Walk.support_dropUntil_subset_support Walk.nil _ hw
    rw [Walk.support_nil, List.mem_singleton] at hw_sup
    exact absurd (hw_sup.trans hz.symm) hne
  | @cons x₁ x₂ _ hadj A' ih =>
    have hA'_path : A'.IsPath := hA.of_cons
    have hx1_not : x₁ ∉ A'.support := (Walk.cons_isPath_iff hadj A').mp hA |>.2
    by_cases hhit' : ∃ z ∈ A'.support, z ∈ S
    · obtain ⟨a, haA', haS, hlastA'⟩ := ih hA'_path hhit'
      have hne : x₁ ≠ a := fun h => hx1_not (h ▸ haA')
      refine ⟨a, List.mem_cons_of_mem _ haA', haS, fun z hz hza => ?_⟩
      have hdrop : (Walk.cons hadj A').dropUntil a (List.mem_cons_of_mem _ haA') =
          A'.dropUntil a haA' := by
        simp [Walk.dropUntil, hne]
      rw [hdrop] at hz
      exact hlastA' z hz hza
    · rcases hhit with ⟨z₀, hz₀, hz₀S⟩
      have hx1S : x₁ ∈ S := by
        rcases List.mem_cons.mp hz₀ with rfl | hz₀'
        · exact hz₀S
        · exact absurd ⟨z₀, hz₀', hz₀S⟩ hhit'
      refine ⟨x₁, Walk.start_mem_support _, hx1S, fun z hz hzx => ?_⟩
      simp only [Walk.dropUntil_first] at hz
      rcases List.mem_cons.mp hz with rfl | hzA'
      · exact absurd rfl hzx
      · exact fun hzS => hhit' ⟨z, hzA', hzS⟩

private theorem mem_edges_shortest_of_cliqueBlocks {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hclique : BlockMetric.CliqueBlocks G) {x y : V} (Q : G.Walk x y)
    (hQ : Q.length = G.dist x y) {e : Sym2 V} (he : e ∈ sepEdges G x y) : e ∈ Q.edges := by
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
        rw [← Q.take_spec huQ, Walk.mem_support_append_iff] at h
        exact h.resolve_right hnot
      have hl1 := length_eq_dist_of_subwalk hQ (Q.isSubwalk_takeUntil huQ)
      have hl2 := length_eq_dist_of_subwalk hQ
        (((Q.takeUntil a huQ).isSubwalk_takeUntil hv_take).trans (Q.isSubwalk_takeUntil huQ))
      have hlen_le := (Q.takeUntil a huQ).length_takeUntil_le_length hv_take
      omega
    let q' := q.takeUntil b hv_in_q
    have hq'_sub : q'.IsSubwalk Q :=
      (q.isSubwalk_takeUntil hv_in_q).trans (Q.isSubwalk_dropUntil huQ)
    have hq'_len : q'.length = 1 := by
      rw [length_eq_dist_of_subwalk hQ hq'_sub]
      exact dist_eq_one_iff_adj.mpr hadj
    have hmem_q' : s(a, b) ∈ q'.edges := by
      cases hq' : q' with
      | nil => simp [hq'] at hq'_len
      | @cons _ w _ hw q'' =>
        rw [hq', Walk.length_cons] at hq'_len
        cases q'' with
        | nil => simp [Walk.edges_cons]
        | cons _ _ =>
          rw [Walk.length_cons] at hq'_len
          omega
    exact Walk.edges_dropUntil_subset_edges Q huQ
      (Walk.edges_takeUntil_subset_edges q hv_in_q hmem_q')
  · exfalso
    let A' := A.dropUntil a haA
    let B' := (B.dropUntil b hbB).reverse
    let W := A'.append (Walk.cons hadj B')
    have hA'_path : A'.IsPath := Walk.isPath_of_isSubwalk (A.isSubwalk_dropUntil haA) hA_path
    have hB'_path : B'.IsPath :=
      (Walk.isPath_of_isSubwalk (B.isSubwalk_dropUntil hbB) hB_path).reverse
    have hA'_sub : ∀ w ∈ A'.support, w ∈ A.support :=
      fun w hw => A.support_dropUntil_subset_support haA hw
    have hB'_sub : ∀ w ∈ B'.support, w ∈ B.support := fun w hw => by
      rw [Walk.support_reverse, List.mem_reverse] at hw
      exact B.support_dropUntil_subset_support hbB hw
    have hu_not_B' : u ∉ B'.support := fun hu => hdisj u ⟨A.end_mem_support, hB'_sub u hu⟩
    have hcons_path : (Walk.cons hadj B').IsPath :=
      (Walk.cons_isPath_iff hadj B').mpr ⟨hB'_path, hu_not_B'⟩
    have hW_disj : A'.support.Disjoint (Walk.cons hadj B').support.tail := by
      rw [List.disjoint_left]
      intro w hwA hwB
      rw [Walk.support_cons, List.tail_cons] at hwB
      exact hdisj w ⟨hA'_sub w hwA, hB'_sub w hwB⟩
    have hW_path : W.IsPath :=
      (Walk.isPath_append A' (Walk.cons hadj B')).mpr ⟨hA'_path, hcons_path.tail, hW_disj⟩
    have hW_len : 2 ≤ W.length := by
      rw [Walk.length_append, Walk.length_cons]
      rcases hne_end with hau | hbv
      · have hpos : 0 < A'.length := by
          by_contra h0
          rw [not_lt, Nat.le_zero, Walk.length_eq_zero_iff] at h0
          exact hau (hA'_path.nil_iff_eq.mp h0)
        omega
      · have hpos : 0 < B'.length := by
          by_contra h0
          rw [not_lt, Nat.le_zero, Walk.length_eq_zero_iff] at h0
          exact hbv (hB'_path.nil_iff_eq.mp h0).symm
        omega
    have hW_int : ∀ w ∈ W.support, w ≠ a → w ≠ b → w ∉ Q.support := by
      intro w hw hwa hwb
      rw [Walk.mem_support_append_iff] at hw
      rcases hw with hwA' | hwB
      · exact hlastA w hwA' hwa
      · rw [Walk.support_cons, List.mem_cons] at hwB
        rcases hwB with rfl | hwB'
        · exact hlastA w A'.end_mem_support hwa
        · rw [Walk.support_reverse, List.mem_reverse] at hwB'
          exact hlastB w hwB' hwb
    have hQba : ∃ Qba : G.Walk b a, Qba.IsPath ∧ 1 ≤ Qba.length ∧
        ∀ w ∈ Qba.support, w ∈ Q.support := by
      by_cases hb_take : b ∈ (Q.takeUntil a haQ).support
      · let Pba := (Q.takeUntil a haQ).dropUntil b hb_take
        have hPba_path : Pba.IsPath := Walk.isPath_of_isSubwalk
          ((Q.takeUntil a haQ).isSubwalk_dropUntil hb_take)
          (Walk.isPath_of_isSubwalk (Q.isSubwalk_takeUntil haQ) hQ_path)
        refine ⟨Pba, hPba_path, ?_, fun w hw => ?_⟩
        · rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero, ne_eq, Walk.length_eq_zero_iff]
          intro h
          exact hab (hPba_path.nil_iff_eq.mp h).symm
        · exact Q.support_takeUntil_subset_support haQ
            ((Q.takeUntil a haQ).support_dropUntil_subset_support hb_take hw)
      · have hb_drop : b ∈ (Q.dropUntil a haQ).support := by
          have h : b ∈ Q.support := hbQ
          rw [← Q.take_spec haQ, Walk.mem_support_append_iff] at h
          exact h.resolve_left hb_take
        let Pab := (Q.dropUntil a haQ).takeUntil b hb_drop
        let Pba := Pab.reverse
        have hPba_path : Pba.IsPath := (Walk.isPath_of_isSubwalk
          ((Q.dropUntil a haQ).isSubwalk_takeUntil hb_drop)
          (Walk.isPath_of_isSubwalk (Q.isSubwalk_dropUntil haQ) hQ_path)).reverse
        refine ⟨Pba, hPba_path, ?_, fun w hw => ?_⟩
        · rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero, ne_eq, Walk.length_eq_zero_iff]
          intro h
          exact hab (hPba_path.nil_iff_eq.mp h).symm
        · rw [Walk.support_reverse, List.mem_reverse] at hw
          exact Q.support_dropUntil_subset_support haQ
            ((Q.dropUntil a haQ).support_takeUntil_subset_support hb_drop hw)
    obtain ⟨Qba, hQba_path, hQba_len, hQba_sup⟩ := hQba
    let c : G.Walk a a := W.append Qba
    have hc_cyc : c.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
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
            exact ((Walk.cons_isPath_iff ha1 Wtail).mp this).2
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
          rw [hW_cons, Walk.cons_append]
          simp only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_copy]
          rw [Walk.isPath_append']
          exact ⟨hW_tail_path.dropLast, hQba_path, hdisj_tail⟩
      · simp only [c, Walk.length_append]
        omega
    obtain ⟨B₀, hS_sub, hB₀⟩ := exists_maximal_ge_of_wellFoundedGT (BlockMetric.NoCut G)
      { w | w ∈ c.support } (cycle_noCut G c hc_cyc)
    have haB₀ : a ∈ B₀ := hS_sub c.start_mem_support
    have hbB₀ : b ∈ B₀ := hS_sub (by
      change b ∈ (W.append Qba).support
      rw [Walk.mem_support_append_iff]
      exact Or.inl W.end_mem_support)
    have huB₀ : u ∈ B₀ := hS_sub (by
      change u ∈ (W.append Qba).support
      rw [Walk.mem_support_append_iff]
      refine Or.inl ?_
      change u ∈ (A'.append (Walk.cons hadj B')).support
      rw [Walk.mem_support_append_iff]
      exact Or.inl A'.end_mem_support)
    have hvB₀ : v ∈ B₀ := hS_sub (by
      change v ∈ (W.append Qba).support
      rw [Walk.mem_support_append_iff]
      refine Or.inl ?_
      change v ∈ (A'.append (Walk.cons hadj B')).support
      rw [Walk.mem_support_append_iff]
      refine Or.inr ?_
      rw [Walk.support_cons, List.mem_cons]
      exact Or.inr B'.start_mem_support)
    rcases hne_end with hau | hbv
    · have hav : a ≠ v := fun h => hdisj a ⟨haA, h ▸ B.end_mem_support⟩
      have hadj_av : G.Adj a v := hclique B₀ hB₀ haB₀ hvB₀ hav
      have hAx := length_eq_dist_of_subwalk hA (A.isSubwalk_takeUntil haA)
      have hAu := length_eq_dist_of_subwalk hA (A.isSubwalk_dropUntil haA)
      have hlenA : (A.takeUntil a haA).length + (A.dropUntil a haA).length = G.dist x u := by
        rw [← Walk.length_append, A.take_spec haA, hA]
      have hau_pos : 0 < G.dist a u := hconn.pos_dist_of_ne hau
      have hdv_le : G.dist x v ≤ G.dist x a + 1 := by
        have := hconn.dist_triangle (u := x) (v := a) (w := v)
        have hadj_dist : G.dist a v = 1 := dist_eq_one_iff_adj.mpr hadj_av
        omega
      omega
    · have hbu : b ≠ u := fun h => hdisj b ⟨h ▸ A.end_mem_support, hbB⟩
      have hadj_bu : G.Adj b u := hclique B₀ hB₀ hbB₀ huB₀ hbu
      have hBy := length_eq_dist_of_subwalk hB (B.isSubwalk_takeUntil hbB)
      have hBv := length_eq_dist_of_subwalk hB (B.isSubwalk_dropUntil hbB)
      have hlenB : (B.takeUntil b hbB).length + (B.dropUntil b hbB).length = G.dist y v := by
        rw [← Walk.length_append, B.take_spec hbB, hB]
      have hbv_pos : 0 < G.dist b v := hconn.pos_dist_of_ne hbv
      have hdu_le : G.dist y u ≤ G.dist y b + 1 := by
        have := hconn.dist_triangle (u := y) (v := b) (w := u)
        have hadj_dist : G.dist b u = 1 := dist_eq_one_iff_adj.mpr hadj_bu
        omega
      omega

private theorem szeged_eq_wiener_of_cliqueBlocks {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hclique : BlockMetric.CliqueBlocks G) :
    szegedIndex G = wienerIndex G := by
  classical
  rw [szegedIndex_eq_sum_sepEdgesSym2, wienerIndex]
  refine Finset.sum_congr rfl fun p _ => ?_
  induction p using Sym2.ind with
  | _ x y =>
    obtain ⟨Q, hQ⟩ := hG.exists_walk_length_eq_dist x y
    have heq : sepEdges G x y = Q.edges.toFinset := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro e he
        rw [List.mem_toFinset]
        exact mem_edges_shortest_of_cliqueBlocks G hG hclique Q hQ he
      · rw [card_edges_toFinset_of_shortest Q hQ]
        exact dist_le_card_sepEdges G hG x y
    simp only [sepEdgesSym2, Sym2.lift_mk, heq, card_edges_toFinset_of_shortest Q hQ]

private theorem exists_dist_two_in_noCut {V : Type*} (G : SimpleGraph V) {B : Set V}
    (hB : BlockMetric.NoCut G B) (hnon : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ¬ G.Adj a b) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ m ∈ B,
      G.Adj x m ∧ G.Adj m y ∧ x ≠ y ∧ ¬ G.Adj x y := by
  have hBconn := (noCut_iff_connected_induce.mp hB).1
  rcases hnon with ⟨a, ha, b, hb, hab, hnadj⟩
  obtain ⟨p, hp⟩ := hBconn.exists_walk_length_eq_dist ⟨a, ha⟩ ⟨b, hb⟩
  have hlen : 2 ≤ p.length := by
    have hpos : 0 < (G.induce B).dist ⟨a, ha⟩ ⟨b, hb⟩ :=
      hBconn.pos_dist_of_ne (fun h => hab (congrArg Subtype.val h))
    have hne1 : (G.induce B).dist ⟨a, ha⟩ ⟨b, hb⟩ ≠ 1 := by
      intro h1
      rw [dist_eq_one_iff_adj] at h1
      exact hnadj h1
    omega
  cases p with
  | nil => simp at hlen
  | @cons _ w1 _ h1 p1 =>
    cases p1 with
    | nil => simp at hlen
    | @cons _ w2 _ h2 p2 =>
      let subw : (G.induce B).Walk ⟨a, ha⟩ w2 := Walk.cons h1 (Walk.cons h2 .nil)
      have hsub : subw.IsSubwalk (Walk.cons h1 (Walk.cons h2 p2)) := ⟨.nil, p2, by simp [subw]⟩
      have hdist2 : (G.induce B).dist ⟨a, ha⟩ w2 = 2 := by
        rw [← length_eq_dist_of_subwalk hp hsub]
        rfl
      have hne2 : a ≠ w2.1 := fun h => by
        have : (⟨a, ha⟩ : B) = w2 := Subtype.ext h
        rw [this, dist_self] at hdist2
        omega
      have hnadj2 : ¬ G.Adj a w2.1 := fun hadj => by
        have : (G.induce B).dist ⟨a, ha⟩ w2 = 1 := dist_eq_one_iff_adj.mpr hadj
        omega
      exact ⟨a, ha, w2.1, w2.2, w1.1, w1.2, h1, h2, hne2, hnadj2⟩

private def walkSlice {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (a b : ℕ)
    (hab : a ≤ b) : G.Walk (p.getVert a) (p.getVert b) :=
  ((p.take b).drop a).copy (by simp [Nat.min_eq_right hab]) rfl

private theorem walkSlice_isSubwalk {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (a b : ℕ) (hab : a ≤ b) : (walkSlice p a b hab).IsSubwalk p :=
  (((p.take b).isSubwalk_drop a).trans (p.isSubwalk_take b)).copy _ _ rfl rfl

private theorem walkSlice_isSubwalk_take {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (a b k : ℕ) (hab : a ≤ b) (hbk : b ≤ k) : (walkSlice p a b hab).IsSubwalk (p.take k) :=
  (((p.take b).isSubwalk_drop a).trans (Walk.take_isSubwalk_take p hbk)).copy _ _ rfl rfl

private theorem walkSlice_length {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ p.length) : (walkSlice p a b hab).length = b - a := by
  rw [walkSlice, Walk.length_copy, Walk.drop_length, Walk.take_length]
  omega

private theorem walkSlice_dist {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) = b - a := by
  have hl := length_eq_dist_of_subwalk hp (walkSlice_isSubwalk p a b hab)
  rw [walkSlice_length p a b hab hb] at hl
  exact hl.symm

private theorem mem_edges_walkSlice {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) {e : Sym2 V}
    (he : e ∈ (walkSlice p a b hab).edges) :
    ∃ i, a ≤ i ∧ i < b ∧ e = s(p.getVert i, p.getVert (i + 1)) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [walkSlice, Walk.edges_copy, Walk.mk_mem_edges_iff_exists] at he
    obtain ⟨j, hj, hsym⟩ := he
    rw [Walk.drop_length, Walk.take_length] at hj
    have hj_lt : j < b - a := by omega
    refine ⟨a + j, Nat.le_add_right a j, by omega, ?_⟩
    rw [Walk.drop_getVert, Walk.drop_getVert, Walk.take_getVert, Walk.take_getVert] at hsym
    rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), ← Nat.add_assoc] at hsym
    exact hsym.symm

private theorem memSdiff {α : Type*} {s : Set α} {a b : α} (ha : a ∈ s) (hne : a ≠ b) :
    a ∈ s \ {b} :=
  ⟨ha, hne⟩

private theorem walk_exists_adj_inc_aux {V : Type*} {G : SimpleGraph V} (f : V → ℕ) {b : V} :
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
    | cons _ _ => simp [Walk.length_cons] at hlen
  | succ k ih =>
    intro a q hlen hq hfab
    cases q with
    | nil => simp at hlen
    | @cons _ y _ hadj q' =>
      have hq'_k : q'.length = k := by
        rw [Walk.length_cons] at hlen
        omega
      have hq'_sub : q'.IsSubwalk (Walk.cons hadj q') := Walk.isSubwalk_cons q' hadj
      have hq'_len : q'.length = G.dist y b := length_eq_dist_of_subwalk hq hq'_sub
      by_cases hxy : f a < f y
      · have hdb : G.dist b y < G.dist b a := by
          rw [dist_comm (u := b) (v := y), dist_comm (u := b) (v := a),
            ← hq, Walk.length_cons, hq'_len]
          omega
        refine ⟨a, y, hadj, Walk.start_mem_support _,
          List.mem_cons_of_mem _ (Walk.start_mem_support _), List.mem_cons_self, hxy, hdb⟩
      · obtain ⟨u, w, huw, hu, hw, he, hlt, hdb⟩ := ih q' hq'_k hq'_len (by omega)
        exact ⟨u, w, huw, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hw,
          List.mem_cons_of_mem _ he, hlt, hdb⟩

private theorem walk_exists_adj_inc {V : Type*} {G : SimpleGraph V} (f : V → ℕ) {a b : V}
    (q : G.Walk a b) (hq : q.length = G.dist a b) (hfab : f a < f b) :
    ∃ u w, G.Adj u w ∧ u ∈ q.support ∧ w ∈ q.support ∧
      s(u, w) ∈ q.edges ∧ f u < f w ∧ G.dist b w < G.dist b u :=
  walk_exists_adj_inc_aux f q.length q rfl hq hfab

private theorem noCut_clique_of_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hEq : szegedIndex G = wienerIndex G)
    (B : Set V) (hB : BlockMetric.NoCut G B) : G.IsClique B := by
  classical
  by_contra hnot
  unfold IsClique Set.Pairwise at hnot
  push Not at hnot
  obtain ⟨x₀, hx₀, y₀, hy₀, m₀, hm₀, hxm₀, hm₀y, hxy₀, hnxy₀⟩ :=
    exists_dist_two_in_noCut G hB hnot
  let isTriple (t : V × V × V) : Prop :=
    t.1 ∈ B ∧ t.2.1 ∈ B ∧ t.2.2 ∈ B ∧
      G.Adj t.1 t.2.2 ∧ G.Adj t.2.2 t.2.1 ∧ t.1 ≠ t.2.1 ∧ ¬ G.Adj t.1 t.2.1
  have avoidConn : ∀ t : V × V × V, isTriple t → (G.induce (B \ {t.2.2})).Connected :=
    fun t ht => (noCut_iff_connected_induce.mp hB).2 t.2.2 ht.2.2.1
      ⟨t.1, ht.1, G.ne_of_adj ht.2.2.2.1⟩
  let avoidDist (t : V × V × V) : ℕ :=
    if h : isTriple t then
      (G.induce (B \ {t.2.2})).dist
        ⟨t.1, memSdiff h.1 (G.ne_of_adj h.2.2.2.1)⟩
        ⟨t.2.1, memSdiff h.2.1 (G.ne_of_adj h.2.2.2.2.1).symm⟩
    else 0
  let cands : Finset (V × V × V) := Finset.univ.filter isTriple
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
  have hx_diff : x ∈ B \ {m} := memSdiff hxB (G.ne_of_adj hxm)
  have hy_diff : y ∈ B \ {m} := memSdiff hyB (G.ne_of_adj hmy).symm
  have hAC : (G.induce (B \ {m})).Connected := avoidConn t ht
  obtain ⟨P, hP_path, hP⟩ := hAC.exists_path_of_dist ⟨x, hx_diff⟩ ⟨y, hy_diff⟩
  obtain ⟨r, hr_def⟩ : ∃ r, r = P.length := ⟨P.length, rfl⟩
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 0 ∨ r = 1 := by omega
    rcases hr1 with h0 | h1
    · rw [hr_def, Walk.length_eq_zero_iff] at h0
      exact absurd (congrArg Subtype.val (hP_path.nil_iff_eq.mp h0)) hxy_ne
    · rw [hr_def, hP, dist_eq_one_iff_adj] at h1
      exact hnxy h1
  have hdist_xy : G.dist x y = 2 := by
    have hd_le : G.dist x y ≤ 2 := dist_le (Walk.cons hxm (Walk.cons hmy .nil))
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
    let Q1 : G.Walk x y := Walk.cons hxm (Walk.cons hmy .nil)
    let Q2 : G.Walk x y := Walk.cons hxz (Walk.cons hzy .nil)
    have hsep1 := sepEdges_eq_edges_of_shortest_of_eq G hconn hEq Q1
      (by simpa [Q1] using hdist_xy.symm)
    have hsep2 := sepEdges_eq_edges_of_shortest_of_eq G hconn hEq Q2
      (by simpa [Q2] using hdist_xy.symm)
    have hmem_e : s(x, z.1) ∈ sepEdges G x y := by
      rw [hsep2]
      simp [Q2]
    rw [hsep1] at hmem_e
    simp only [Q1, Walk.edges_cons, Walk.edges_nil, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.notMem_empty, or_false, Sym2.eq_iff] at hmem_e
    rcases hmem_e with (⟨_, hzm⟩ | ⟨hxm', _⟩) | (⟨hxm', _⟩ | ⟨hxy', _⟩)
    · exact z.2.2 hzm
    · exact (G.ne_of_adj hxm) hxm'
    · exact (G.ne_of_adj hxm) hxm'
    · exact hxy_ne hxy'
  have hP_dist : ∀ a b : ℕ, a ≤ b → b ≤ r →
      (G.induce (B \ {m})).dist (P.getVert a) (P.getVert b) = b - a :=
    fun a b hab hb => walkSlice_dist P (by simpa [P.getVert_zero, P.getVert_length] using hP)
      hab (hr_def ▸ hb)
  let Pm := P.map (Embedding.induce (G := G) (B \ {m})).toHom
  have hxm_map : G.Adj m ((Embedding.induce (G := G) (B \ {m})).toHom ⟨x, hx_diff⟩) := hxm.symm
  have hmy_map : G.Adj ((Embedding.induce (G := G) (B \ {m})).toHom ⟨y, hy_diff⟩) m := hmy.symm
  let C : G.Walk m m := Walk.cons hxm_map (Pm.concat hmy_map)
  have hL_eq : C.length = r + 2 := by
    dsimp only [C, Pm]
    rw [Walk.length_cons, Walk.length_concat, Walk.length_map, hr_def]
  obtain ⟨L, hL_def⟩ : ∃ L, L = C.length := ⟨C.length, rfl⟩
  let v : ℕ → V := C.getVert
  have hv0 : v 0 = m := Walk.getVert_zero C
  have hv1 : v 1 = x := Walk.getVert_zero _
  have hv_inner : ∀ i, 1 ≤ i → i ≤ r + 1 → v i = (P.getVert (i - 1)).1 := by
    intro i hi1 hir
    cases i with
    | zero => omega
    | succ k =>
      have hk_len : k < (Pm.concat hmy_map).length := by
        dsimp only [Pm]
        rw [Walk.length_concat, Walk.length_map, ← hr_def]
        omega
      change (Pm.concat hmy_map).getVert k = (P.getVert k).1
      rw [← Walk.getVert_dropLast hk_len, Walk.dropLast_concat, Walk.getVert_copy,
        Walk.getVert_map]
      rfl
  have hvr1 : v (r + 1) = y := by
    rw [hv_inner (r + 1) (by omega) le_rfl, Nat.add_sub_cancel, hr_def]
    exact congrArg Subtype.val P.getVert_length
  have hadj_v : ∀ i < L, G.Adj (v i) (v (i + 1)) := fun i hi =>
    C.adj_getVert_succ (hL_def ▸ hi)
  have hv_memB : ∀ i, i < L → v i ∈ B := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; exact hmB
    · have hir : i ≤ r + 1 := by omega
      rw [hv_inner i (by omega) hir]
      exact (P.getVert (i - 1)).2.1
  have hv_inj : ∀ i j, i < L → j < L → v i = v j → i = j := by
    intro i j hi hj hij
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · exfalso
      have hir : j ≤ r + 1 := by omega
      rw [hi0, hv0, hv_inner j (by omega) hir] at hij
      exact (P.getVert (j - 1)).2.2 hij.symm
    · exfalso
      have hir : i ≤ r + 1 := by omega
      rw [hj0, hv0, hv_inner i (by omega) hir] at hij
      exact (P.getVert (i - 1)).2.2 hij
    · have hi_le : i ≤ r + 1 := by omega
      have hj_le : j ≤ r + 1 := by omega
      rw [hv_inner i (by omega) hi_le, hv_inner j (by omega) hj_le] at hij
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
          have hvj : v j = (P.getVert (j - 1)).1 := hv_inner j (by omega) (by omega)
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
              rw [this, dist_self] at hd_y
              omega
            have hnadj_vy : ¬ G.Adj (v 2) y := fun _ => by
              have h1 : (G.induce (B \ {m})).Adj (P.getVert 1) ⟨y, hy_diff⟩ := by
                change G.Adj (P.getVert 1).1 y
                rwa [← hvj]
              have h1' : (G.induce (B \ {m})).dist (P.getVert 1) ⟨y, hy_diff⟩ = 1 :=
                dist_eq_one_iff_adj.mpr h1
              omega
            have ht' : isTriple (v 2, y, m) :=
              ⟨hv_memB 2 hj, hyB, hmB, hm_vj.symm, hmy, hne_vy, hnadj_vy⟩
            have hmem' : (v 2, y, m) ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩
            have hle := hmin (v 2, y, m) hmem'
            have hdx_m : avoidDist t = r := by
              simp only [avoidDist, ht, ↓reduceDIte]
              have hd := congr (congrArg (G.induce (B \ {m})).dist
                (Subtype.ext rfl :
                  (⟨t.1, memSdiff ht.1 (G.ne_of_adj ht.2.2.2.1)⟩ : ↥(B \ {m})) =
                    ⟨x, hx_diff⟩))
                (Subtype.ext rfl :
                  (⟨t.2.1, memSdiff ht.2.1 (G.ne_of_adj ht.2.2.2.2.1).symm⟩ : ↥(B \ {m})) =
                    ⟨y, hy_diff⟩)
              exact hd.trans (hP.symm.trans hr_def.symm)
            have hdx' : avoidDist (v 2, y, m) = r - 1 := by
              simp only [avoidDist, ht', ↓reduceDIte]
              have hd := congr (congrArg (G.induce (B \ {m})).dist
                (Subtype.ext hvj :
                  (⟨v 2, memSdiff ht'.1 (G.ne_of_adj ht'.2.2.2.1)⟩ : ↥(B \ {m})) =
                    P.getVert 1))
                (Subtype.ext rfl :
                  (⟨y, memSdiff ht'.2.1 (G.ne_of_adj ht'.2.2.2.2.1).symm⟩ : ↥(B \ {m})) =
                    ⟨y, hy_diff⟩)
              exact hd.trans hd_y
            omega
          · have hd_x :
                (G.induce (B \ {m})).dist ⟨x, hx_diff⟩ (P.getVert (j - 1)) = j - 1 := by
              have h0j := hP_dist 0 (j - 1) (Nat.zero_le _) (by omega)
              rw [Nat.sub_zero] at h0j
              exact (congrArg (fun z => (G.induce (B \ {m})).dist z (P.getVert (j - 1)))
                P.getVert_zero.symm).trans h0j
            have hne_xv : x ≠ v j := fun h => by
              have : (⟨x, hx_diff⟩ : ↥(B \ {m})) = P.getVert (j - 1) :=
                Subtype.ext (h.trans hvj)
              rw [← this, dist_self] at hd_x
              omega
            have hnadj_xv : ¬ G.Adj x (v j) := fun _ => by
              have h1 : (G.induce (B \ {m})).Adj ⟨x, hx_diff⟩ (P.getVert (j - 1)) := by
                change G.Adj x (P.getVert (j - 1)).1
                rwa [← hvj]
              have h1' : (G.induce (B \ {m})).dist ⟨x, hx_diff⟩ (P.getVert (j - 1)) = 1 :=
                dist_eq_one_iff_adj.mpr h1
              omega
            have ht' : isTriple (x, v j, m) :=
              ⟨hxB, hv_memB j hj, hmB, hxm, hm_vj, hne_xv, hnadj_xv⟩
            have hmem' : (x, v j, m) ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩
            have hle := hmin (x, v j, m) hmem'
            have hdx_m : avoidDist t = r := by
              simp only [avoidDist, ht, ↓reduceDIte]
              have hd := congr (congrArg (G.induce (B \ {m})).dist
                (Subtype.ext rfl :
                  (⟨t.1, memSdiff ht.1 (G.ne_of_adj ht.2.2.2.1)⟩ : ↥(B \ {m})) =
                    ⟨x, hx_diff⟩))
                (Subtype.ext rfl :
                  (⟨t.2.1, memSdiff ht.2.1 (G.ne_of_adj ht.2.2.2.2.1).symm⟩ : ↥(B \ {m})) =
                    ⟨y, hy_diff⟩)
              exact hd.trans (hP.symm.trans hr_def.symm)
            have hdx' : avoidDist (x, v j, m) = j - 1 := by
              simp only [avoidDist, ht', ↓reduceDIte]
              have hd := congr (congrArg (G.induce (B \ {m})).dist
                (Subtype.ext rfl :
                  (⟨x, memSdiff ht'.1 (G.ne_of_adj ht'.2.2.2.1)⟩ : ↥(B \ {m})) =
                    ⟨x, hx_diff⟩))
                (Subtype.ext hvj :
                  (⟨v j, memSdiff ht'.2.1 (G.ne_of_adj ht'.2.2.2.2.1).symm⟩ : ↥(B \ {m})) =
                    P.getVert (j - 1))
              exact hd.trans hd_x
            omega
    · by_cases hstep : j = i + 1
      · exact Or.inl hstep
      · exfalso
        have hvi : v i = (P.getVert (i - 1)).1 := hv_inner i (by omega) (by omega)
        have hvj : v j = (P.getVert (j - 1)).1 := hv_inner j (by omega) (by omega)
        have h1 : (G.induce (B \ {m})).Adj (P.getVert (i - 1)) (P.getVert (j - 1)) := by
          change G.Adj (P.getVert (i - 1)).1 (P.getVert (j - 1)).1
          rwa [← hvi, ← hvj]
        have hd1 : (G.induce (B \ {m})).dist (P.getVert (i - 1)) (P.getVert (j - 1)) = 1 :=
          dist_eq_one_iff_adj.mpr h1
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
      exact dist_eq_one_iff_adj.mpr hmy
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
        have hd1 : G.dist (v i) (v (i + 1)) = 1 := dist_eq_one_iff_adj.mpr hadj_i
        omega
      by_cases hi0 : i = 0
      · subst hi0; rw [hv0, hv1, dist_eq_one_iff_adj.mpr hxm.symm]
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
      exact dist_eq_one_iff_adj.mpr hxm.symm
    omega
  let W0k : G.Walk (v 0) (v k) := walkSlice C 0 k (Nat.zero_le k)
  have hW0k : W0k.length = G.dist (v 0) (v k) := by
    rw [walkSlice_length C 0 k (Nat.zero_le k) (by omega), Nat.sub_zero, hf_eq k le_rfl]
  have hf_kp1 : G.dist (v 0) (v (k + 1)) = k - 1 ∨ G.dist (v 0) (v (k + 1)) = k := by
    have hdk : G.dist (v 0) (v k) = k := hf_eq k le_rfl
    have hadj_k : G.Adj (v k) (v (k + 1)) := hadj_v k (by omega)
    rcases hadj_k.diff_dist_adj (u := v 0) with h | h | h <;> omega
  rcases hf_kp1 with hkm1 | hkeq
  · obtain ⟨Q, hQ⟩ := hconn.exists_walk_length_eq_dist (v 0) (v (k + 1))
    let Q' : G.Walk (v 0) (v k) := Q.concat (hadj_v k (by omega)).symm
    have hQ' : Q'.length = G.dist (v 0) (v k) := by
      rw [Walk.length_concat, hQ, hkm1, hf_eq k le_rfl]
      omega
    have hsep1 := sepEdges_eq_edges_of_shortest_of_eq G hconn hEq W0k hW0k
    have hsep2 := sepEdges_eq_edges_of_shortest_of_eq G hconn hEq Q' hQ'
    have he_mem : s(v (k + 1), v k) ∈ sepEdges G (v 0) (v k) := by
      rw [hsep2]
      simp [Q']
    rw [hsep1, List.mem_toFinset] at he_mem
    obtain ⟨i, _, hi2, heq⟩ := mem_edges_walkSlice C (Nat.zero_le k) (by omega) he_mem
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h2, _⟩
    · have := hv_inj (k + 1) i (by omega) (by omega) h1
      omega
    · have := hv_inj (k + 1) (i + 1) (by omega) (by omega) h2
      omega
  · have hwalk_sub_dist : ∀ a b : ℕ, a ≤ b → b ≤ k → G.dist (v a) (v b) = b - a := by
      intro a b hab hb
      have h0k_len : (C.take k).length = G.dist m (v k) := by
        rw [Walk.take_length, Nat.min_eq_left (by omega), ← hv0, hf_eq k le_rfl]
      have hsub := walkSlice_isSubwalk_take C a b k hab hb
      have hl := length_eq_dist_of_subwalk h0k_len hsub
      rw [walkSlice_length C a b hab (by omega)] at hl
      exact hl.symm
    have hg_le : ∀ i, i ≤ k + 1 → G.dist (v i) (v (k + 1)) ≤ k + 1 - i := by
      intro i hi
      let w := walkSlice C i (k + 1) hi
      have hw : w.length = k + 1 - i := walkSlice_length C i (k + 1) hi (by omega)
      exact (dist_le w).trans hw.le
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
        rw [hv0, hv1]; exact dist_eq_one_iff_adj.mpr hxm.symm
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
          have h13 : G.Adj (v 1) (v 3) := dist_eq_one_iff_adj.mp hg1_lt
          exact hnadj_v 1 3 (by omega) (by omega) (by omega) (fun h => by omega) h13
        let sSet := Finset.Icc 1 (k - 2) |>.filter fun j =>
          G.dist (v j) (v (k + 1)) < k + 1 - j
        have hs_ne : sSet.Nonempty := by
          refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩⟩
          omega
        let s := sSet.max' hs_ne
        have hs_mem : s ∈ sSet := Finset.max'_mem sSet hs_ne
        rw [Finset.mem_filter, Finset.mem_Icc] at hs_mem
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
        have hds : G.dist (v (s + 1)) (v s) = 1 := dist_eq_one_iff_adj.mpr hadj_s.symm
        refine ⟨s, hsk2, hsp1_eq, by omega⟩
    obtain ⟨s, hsk2, hsp1_eq, hgs⟩ := hs_ex
    let W_sp1 : G.Walk (v (s + 1)) (v (k + 1)) := walkSlice C (s + 1) (k + 1) (by omega)
    have hW_sp1 : W_sp1.length = G.dist (v (s + 1)) (v (k + 1)) := by
      rw [walkSlice_length C (s + 1) (k + 1) (by omega) (by omega), hsp1_eq]
      omega
    have hsep_W := sepEdges_eq_edges_of_shortest_of_eq G hconn hEq W_sp1 hW_sp1
    rcases hgs with hgs_eq | hgs_m1
    · obtain ⟨Qs, hQs⟩ := hconn.exists_walk_length_eq_dist (v s) (v (k + 1))
      have hf_start : G.dist (v (s + 1)) (v s) = 1 :=
        dist_eq_one_iff_adj.mpr (hadj_v s (by omega)).symm
      have hf_lt : G.dist (v (s + 1)) (v s) < G.dist (v (s + 1)) (v (k + 1)) := by
        rw [hf_start, hsp1_eq]
        omega
      obtain ⟨u, w, huw, hu_sup, hw_sup, _, hlt_u, hdk1_w⟩ :=
        walk_exists_adj_inc (fun z => G.dist (v (s + 1)) z) Qs hQs hf_lt
      have he_sep : s(u, w) ∈ sepEdges G (v (s + 1)) (v (k + 1)) := by
        rw [mem_sepEdges_mk_iff G huw]
        exact Or.inl ⟨hlt_u, hdk1_w⟩
      rw [hsep_W, List.mem_toFinset] at he_sep
      obtain ⟨i, hi1, hi2, he_eq⟩ := mem_edges_walkSlice C (by omega) (by omega) he_sep
      have hit_not : ∀ z, z ∈ Qs.support → ∀ j, s + 1 ≤ j → j ≤ k → z ≠ v j := by
        intro z hz j hj1 hj2 rfl
        have hlen1 := length_eq_dist_of_subwalk hQs (Qs.isSubwalk_takeUntil hz)
        have hlen2 := length_eq_dist_of_subwalk hQs (Qs.isSubwalk_dropUntil hz)
        have hsum : (Qs.takeUntil (v j) hz).length + (Qs.dropUntil (v j) hz).length = k - s := by
          rw [← Walk.length_append, Qs.take_spec hz, hQs, hgs_eq]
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
        Walk.cons (hadj_v s (by omega)).symm Rs
      have hRs' : Rs'.length = G.dist (v (s + 1)) (v (k + 1)) := by
        rw [Walk.length_cons, hRs, hgs_m1, hsp1_eq]
        omega
      have hsep_R := sepEdges_eq_edges_of_shortest_of_eq G hconn hEq Rs' hRs'
      have he_mem : s(v (s + 1), v s) ∈ sepEdges G (v (s + 1)) (v (k + 1)) := by
        rw [hsep_R]
        simp [Rs']
      rw [hsep_W, List.mem_toFinset] at he_mem
      obtain ⟨i, hi1, hi2, he_eq⟩ := mem_edges_walkSlice C (by omega) (by omega) he_mem
      rw [Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨_, hvs⟩ | ⟨_, hvs⟩
      · have := hv_inj s (i + 1) (by omega) (by omega) hvs
        omega
      · have := hv_inj s i (by omega) (by omega) hvs
        omega

private theorem noCut_clique_of_isAcyclic {V : Type*} (G : SimpleGraph V) (hacyc : G.IsAcyclic)
    (B : Set V) (hB : BlockMetric.NoCut G B) : G.IsClique B := by
  by_contra hnot
  unfold IsClique Set.Pairwise at hnot
  push Not at hnot
  obtain ⟨x, hx, y, hy, m, hm, hxm, hmy, hxy, _⟩ := exists_dist_two_in_noCut G hB hnot
  have hxm_ne : x ≠ m := G.ne_of_adj hxm
  have hym_ne : y ≠ m := (G.ne_of_adj hmy).symm
  have hx_diff : x ∈ B \ {m} := memSdiff hx hxm_ne
  have hy_diff : y ∈ B \ {m} := memSdiff hy hym_ne
  have hconn_m : (G.induce (B \ {m})).Connected :=
    (noCut_iff_connected_induce.mp hB).2 m hm ⟨x, hx, hxm_ne⟩
  obtain ⟨p, hp_path, _⟩ := hconn_m.exists_path_of_dist ⟨x, hx_diff⟩ ⟨y, hy_diff⟩
  let q := p.map (Embedding.induce (G := G) (B \ {m})).toHom
  have hq_path : q.IsPath := hp_path.map (Embedding.induce (G := G) _).injective
  have hm_not : m ∉ q.support := by
    intro hm_in
    dsimp only [q] at hm_in
    rw [Walk.support_map, List.mem_map] at hm_in
    rcases hm_in with ⟨w, _, hwm⟩
    exact w.2.2 hwm
  have hq_pos : 1 ≤ q.length := by
    rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero, ne_eq, Walk.length_eq_zero_iff]
    intro h
    exact hxy (hq_path.nil_iff_eq.mp h)
  have hqm_x : G.Adj m ((Embedding.induce (G := G) (B \ {m})).toHom ⟨x, hx_diff⟩) := hxm.symm
  have hqm_y : G.Adj ((Embedding.induce (G := G) (B \ {m})).toHom ⟨y, hy_diff⟩) m := hmy.symm
  let c : G.Walk m m := Walk.cons hqm_x (q.concat hqm_y)
  have hc_cyc : c.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · simp only [c, Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_copy]
      exact hq_path.concat hm_not hqm_y
    · simp only [c, Walk.length_cons, Walk.length_concat]
      omega
  exact hacyc c hc_cyc

end SzegedWienerHelpers

/-- **Klavžar–Rajapakse–Gutman Szeged–Wiener theorem.** Let `G` be a finite connected simple
graph with path distance `G.dist`. Then `wienerIndex G ≤ szegedIndex G`, with equality if and only
if every block of `G` induces a clique (`SimpleGraph.BlockMetric.CliqueBlocks G`, equivalently
`∀ B, G.IsBlockSet B → G.IsClique B`).

Source: M. Knor, R. Škrekovski and A. Tepeh, *Mathematical aspects of Wiener index*, Ars
Mathematica Contemporanea 11 (2016) 327–352, https://doi.org/10.26493/1855-3974.795.ebf
(Section 11, p. 345), crediting the inequality to S. Klavžar, A. Rajapakse and I. Gutman (1996)
and the characterization of equality to A. A. Dobrynin and I. Gutman (1995). -/
public theorem wienerIndex_le_szegedIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    wienerIndex G ≤ szegedIndex G ∧
      (szegedIndex G = wienerIndex G ↔ BlockMetric.CliqueBlocks G) := by
  classical
  exact ⟨wienerIndex_le_szegedIndex_aux G hG,
   ⟨fun hEq B hB => noCut_clique_of_eq G hG hEq B hB.1,
    fun hclique => szeged_eq_wiener_of_cliqueBlocks G hG hclique⟩⟩

/-- **Szeged and Wiener indices agree on finite trees.** For every finite tree `T`, the Szeged
index `szegedIndex T` equals the Wiener index `wienerIndex T`.

Source: M. Knor, R. Škrekovski and A. Tepeh, *Mathematical aspects of Wiener index*, Ars
Mathematica Contemporanea 11 (2016) 327–352, https://doi.org/10.26493/1855-3974.795.ebf
(Section 2, p. 329). -/
public theorem szegedIndex_eq_wienerIndex_of_isTree {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) :
    szegedIndex T = wienerIndex T := by
  classical
  exact (wienerIndex_le_szegedIndex T hT.connected).2.mpr fun B hB =>
    noCut_clique_of_isAcyclic T hT.isAcyclic B hB.1

end SimpleGraph
