/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.EdgeInequalities

/-!
# Deleting independent vertices and their neighbors
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

variable {V : Type} {G : SimpleGraph V} {k l : ℕ} {s t : Finset V}

/-- Two disjoint finite independent sets with no edges between them have combined size at most
`k` if the graph has no independent set of size `k + 1`. -/
theorem separate (hi : Gᶜ.CliqueFree (k + 1)) (hs : G.IsIndepSet s) (ht : G.IsIndepSet t)
    (hd : Disjoint s t) (hn : ∀ x ∈ s, ∀ y ∈ t, ¬ G.Adj x y) : s.card + t.card ≤ k := by
  classical
  rw [← Finset.card_union_of_disjoint hd]
  have hu : G.IsIndepSet (↑(s ∪ t) : Set V) := by
    intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hs hx hy hne
    · exact hn _ hx _ hy
    · exact fun he => hn _ hy _ hx he.symm
    · exact ht hx hy hne
  by_contra! h
  obtain ⟨u, hsub, hcard⟩ := Finset.exists_subset_card_eq (s := s ∪ t) h
  exact hi u ⟨G.isClique_compl.mpr (hu.mono hsub), hcard⟩

/-- If a graph has independence number at most `k` and a finite independent set `s` satisfies
`s.card + l > k`, then the graph induced on any disjoint finite set `t` with no edges to `s`
has no independent `l`-set. -/
theorem restrict_independence (hi : Gᶜ.CliqueFree (k + 1)) (hs : G.IsIndepSet s)
    (hd : Disjoint s t) (hn : ∀ x ∈ s, ∀ y ∈ t, ¬ G.Adj x y) (h : k < s.card + l) :
    (G.induce (t : Set V))ᶜ.CliqueFree l := by
  rw [show (G.induce (t : Set V))ᶜ = Gᶜ.induce (t : Set V) by
    ext x y
    change (x ≠ y ∧ ¬ G.Adj x.val y.val) ↔ x.val ≠ y.val ∧ ¬ G.Adj x.val y.val
    rw [Ne, Ne, Subtype.ext_iff], Gᶜ.cliqueFree_induce_iff]
  intro u hu hc
  have sub : u ⊆ t := fun _ hv => hu hv
  have := separate hi hs (G.isClique_compl.mp hc.1) (hd.mono_right sub)
    (fun x hx y hy => hn x hx y (sub hy))
  rw [hc.2] at this
  exact h.not_ge this

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {x y v : V}

omit [DecidableEq V] in
/-- In a finite graph, if `x` belongs to a vertex set `s` and has a neighbor outside `s`, then
its degree in the graph induced on `s` is strictly less than its original degree. -/
theorem degree_loss (hx : x ∈ s) (hy : y ∉ s) (hxy : G.Adj x y) :
    (G.induce (s : Set V)).degree ⟨x, hx⟩ < G.degree x := by
  classical
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (Function.Embedding.subtype (· ∈ (s : Set V))),
    ← G.card_neighborFinset_eq_degree]
  have he := G.map_neighborFinset_induce (s := (s : Set V)) ⟨x, hx⟩
  refine lt_of_eq_of_lt (b := (G.neighborFinset x ∩ (s : Set V).toFinset).card) ?_ ?_
  · convert! congrArg Finset.card he using 1 <;> apply congrArg Finset.card <;> ext u <;> simp
  apply Finset.card_lt_card
  refine ⟨Finset.inter_subset_left, fun sub => ?_⟩
  have h := (Finset.mem_inter.mp (sub ((G.mem_neighborFinset ..).mpr hxy))).2
  exact hy (Set.mem_toFinset.mp h)

/-- Let `x` and `y` be distinct neighbors of one vertex in a finite triangle-free graph of
independence number at most `k + 2`. The graph on their common non-neighbors is triangle-free
with independence number at most `k`. Its order plus the two degrees and one is at least the
order of the original graph. -/
theorem joint (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree (k + 3))
    (hx : G.Adj v x) (hy : G.Adj v y) (hne : x ≠ y) :
    let m := Gᶜ.neighborFinset x ∩ Gᶜ.neighborFinset y
    (G.induce (m : Set V)).CliqueFree 3 ∧ (G.induce (m : Set V))ᶜ.CliqueFree (k + 1) ∧
    Fintype.card V ≤ m.card + G.degree x + G.degree y + 1 := by
  let m := Gᶜ.neighborFinset x ∩ Gᶜ.neighborFinset y
  refine ⟨(G.cliqueFree_induce_iff _ _).mpr ht.cliqueFreeOn, ?_, ?_⟩
  · have hind : G.IsIndepSet (↑({x, y} : Finset V) : Set V) := by
      apply (G.isIndepSet_neighborSet_of_triangleFree ht v).mono
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · exact (Finset.mem_singleton.mp hz).symm ▸ hy
    have no (a) (ha : a ∈ ({x, y} : Finset V)) (b) (hb : b ∈ m) : a ≠ b ∧ ¬ G.Adj a b := by
      obtain ⟨hx', hy'⟩ := Finset.mem_inter.mp hb
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact (_root_.SimpleGraph.compl_adj ..).mp ((Gᶜ.mem_neighborFinset ..).mp hx')
      · rw [Finset.mem_singleton.mp ha]
        exact (_root_.SimpleGraph.compl_adj ..).mp ((Gᶜ.mem_neighborFinset ..).mp hy')
    exact restrict_independence hi hind
      (Finset.disjoint_left.mpr fun a ha hb => (no a ha a hb).1 rfl)
      (fun a ha b hb => (no a ha b hb).2) (by rw [Finset.card_pair hne]; omega)
  · have sub : Gᶜ.neighborFinset x ∪ Gᶜ.neighborFinset y ⊆ Finset.univ.erase v := by
      intro z hz
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      rcases Finset.mem_union.mp hz with hz | hz
      · exact ((_root_.SimpleGraph.compl_adj ..).mp
          ((Gᶜ.mem_neighborFinset ..).mp hz)).2 hx.symm
      · exact ((_root_.SimpleGraph.compl_adj ..).mp
          ((Gᶜ.mem_neighborFinset ..).mp hz)).2 hy.symm
    have hcard := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard
    have eq := Finset.card_union_add_card_inter (Gᶜ.neighborFinset x) (Gᶜ.neighborFinset y)
    rw [Gᶜ.card_neighborFinset_eq_degree, Gᶜ.card_neighborFinset_eq_degree,
      G.degree_compl, G.degree_compl] at eq
    have hv := G.degree_lt_card_verts v
    omega

/-- In a finite triangle-free graph, deleting the closed neighborhood of a minimum-degree
vertex of degree `d` costs at least `d²` edges plus `j` for each neighbor of degree at least
`d + j`. The inequality counts the neighbors below that threshold instead. -/
theorem cheapNeighbors (ht : G.CliqueFree 3) (v : V) {d : ℕ}
    (hd : G.degree v = d) (hmin : ∀ y, d ≤ G.degree y) (j : ℕ) :
    (Core G v).edgeFinset.card + d ^ 2 + j * d ≤ G.edgeFinset.card +
      j * ((G.neighborFinset v).filter fun y => G.degree y < d + j).card := by
  let N := G.neighborFinset v
  have h : ∑ y ∈ N, (d + j) ≤
      ∑ y ∈ N, (G.degree y + if G.degree y < d + j then j else 0) := by
    apply Finset.sum_le_sum
    intro y _
    have := hmin y
    split <;> omega
  rw [Finset.sum_const, smul_eq_mul, show N.card = d from hd, Nat.mul_add, ← sq,
    Nat.mul_comm d j, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul, Nat.mul_comm _ j] at h
  have he : (Core G v).edgeFinset.card + ∑ y ∈ N, G.degree y = G.edgeFinset.card :=
    delete_neighborhood_edges ht v
  rw [← he, Nat.add_assoc, Nat.add_assoc _ (∑ y ∈ N, G.degree y)]
  exact Nat.add_le_add_left h _

omit [DecidableEq V] in
/-- A finite triangle-free graph of minimum degree `d` and independence number at most
`k ≤ 2d`, with a vertex of degree `d` and one of higher degree, has an edge joining a vertex of
degree `d` to one of higher degree. -/
theorem touches_higher (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree (k + 1)) {d : ℕ}
    (hmin : ∀ y, d ≤ G.degree y) (hx : G.degree x = d) (hy : d < G.degree y)
    (hk : k ≤ 2 * d) :
    ∃ v z, G.degree v = d ∧ G.Adj v z ∧ d < G.degree z := by
  by_contra! h
  have low (a) (ha : a ∈ G.neighborFinset x) : G.degree a = d :=
    le_antisymm (h x a hx ((G.mem_neighborFinset ..).mp ha)) (hmin a)
  have high (a) (ha : a ∈ G.neighborFinset y) : d < G.degree a := by
    by_contra! he
    exact hy.not_ge (h a y (le_antisymm he (hmin a)) ((G.mem_neighborFinset ..).mp ha).symm)
  have hp (a : V) : G.IsIndepSet (G.neighborFinset a) := by
    rw [G.coe_neighborFinset]
    exact G.isIndepSet_neighborSet_of_triangleFree ht a
  have hs := separate hi (hp x) (hp y) (Finset.disjoint_left.mpr fun a ha hb =>
    (high a hb).ne (low a ha).symm) (fun a ha b hb hab =>
      (high b hb).not_ge (h a b (low a ha) hab))
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hs
  omega

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
