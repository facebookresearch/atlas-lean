/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.BipartiteCut

/-!
# Twenty vertices at the 44-edge cap

In a triangle-free graph of order twenty with no independent seven-set, at most 44 edges,
and minimum degree four, suppose every degree-four root leaves at least 27 edges.
The higher-degree vertices then induce a dense graph whose independent part can be
enlarged outside it.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If deleting the closed neighborhood of a degree-four vertex in a finite triangle-free graph
of minimum degree at least four costs at most seventeen edges, at least three of its neighbors
have degree four and at most one has larger degree. -/
theorem fourSplit (ht : G.CliqueFree 3) (hm : ∀ x, 4 ≤ G.degree x)
    {x : V} (h : G.degree x = 4) (he : G.edgeFinset.card ≤ (Core G x).edgeFinset.card + 17) :
    let H := Finset.univ.filter (fun y => 4 < G.degree y)
    3 ≤ (Hᶜ.filter (G.Adj x)).card ∧ (H.filter (G.Adj x)).card ≤ 1 := by
  let H := Finset.univ.filter (fun y => 4 < G.degree y)
  have high (y) : y ∈ H ↔ 4 < G.degree y := by simp [H]
  have hnbr := cheapNeighbors ht x h hm 1
  have eq : H.filter (G.Adj x) =
      (G.neighborFinset x).filter (fun y => ¬ G.degree y < 4 + 1) := by
    ext y
    simp only [Finset.mem_filter, high, G.mem_neighborFinset, Nat.lt_succ_iff, not_le, and_comm]
  have eq' : Hᶜ.filter (G.Adj x) =
      (G.neighborFinset x).filter (fun y => G.degree y < 4 + 1) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_compl, high, G.mem_neighborFinset,
      Nat.lt_succ_iff, not_lt, and_comm]
  have hh := Finset.card_filter_add_card_filter_not (s := G.neighborFinset x)
    (fun y => G.degree y < 4 + 1)
  rw [G.card_neighborFinset_eq_degree] at hh
  change 3 ≤ (Hᶜ.filter (G.Adj x)).card ∧ (H.filter (G.Adj x)).card ≤ 1
  rw [eq, eq']
  omega

-- If every minimum-degree root leaves too many edges, each such vertex has at most
-- one higher-degree neighbor, and that neighbor must have degree five.
private theorem four_root (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hi : Gᶜ.CliqueFree 7) (he : G.edgeFinset.card ≤ 44) (hm : ∀ x, 4 ≤ G.degree x)
    {u : V} (hu : G.degree u = 4) :
    ∃ v, G.degree v = 4 ∧ (Core G v).edgeFinset.card ≤ 26 := by
  by_contra! bad
  have hlow : 42 ≤ G.edgeFinset.card := preliminary 20 G hn ht hi
  let _ := G.symm
  let H := Finset.univ.filter (fun x => 4 < G.degree x)
  have high (x) : x ∈ H ↔ 4 < G.degree x := by simp [H]
  have low (x) (hx : x ∈ Hᶜ) : G.degree x = 4 :=
    le_antisymm (le_of_not_gt (mt (high x).mpr (Finset.mem_compl.mp hx))) (hm x)
  have small (x) (hx : x ∈ Hᶜ) : (H.filter (G.Adj x)).card ≤ 1 := by
    have h := low x hx
    have hc := bad x h
    exact (fourSplit ht hm h (by omega)).2
  have hcross := count_le small
  rw [Rel.card_interedges_comm, mul_one] at hcross
  have card := H.card_add_card_compl
  have sum := Finset.sum_add_sum_compl H (fun x => G.degree x)
  rw [G.sum_degrees_eq_twice_card_edges, Finset.sum_congr rfl low, Finset.sum_const,
    smul_eq_mul] at sum
  have split := split_degrees G H H
  have full : G.edgeFinset.card = 44 := by
    obtain ⟨y, hy⟩ : ∃ y, 4 < G.degree y := by
      by_contra! h
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => h v)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hn,
        G.sum_degrees_eq_twice_card_edges] at hsum
      omega
    obtain ⟨v, z, hv, hz, hdz⟩ := touches_higher ht hi hm hu hy (by decide)
    have := extraCost (j := 1) ht hv hm hz hdz
    have := bad v hv
    omega
  have five (v) (hv : v ∈ H) : G.degree v = 5 := by
    have hv' := (high v).mp hv
    by_contra h
    have hd : 4 + 2 ≤ G.degree v := by omega
    have hs : ∑ _x ∈ H, 5 < ∑ x ∈ H, G.degree x :=
      Finset.sum_lt_sum (fun x hx => (high x).mp hx) ⟨v, hv, hd⟩
    rw [Finset.sum_const, smul_eq_mul] at hs
    let N := G.neighborFinset v
    have sub : N ⊆ H := by
      intro x hx
      by_contra hnot
      have hx4 := low x (Finset.mem_compl.mpr hnot)
      have hbad := bad x hx4
      have := extraCost ht hx4 hm ((G.mem_neighborFinset ..).mp hx).symm hd
      omega
    have cn : N.card = G.degree v := G.card_neighborFinset_eq_degree _
    have hl := Finset.card_le_card sub
    have hu' : G.degree v < 7 := G.degree_lt_of_cliqueFree_three ht hi v
    have hind : G.IsIndepSet N := by
      rw [show (N : Set V) = G.neighborSet v from G.coe_neighborFinset _]
      exact G.isIndepSet_neighborSet_of_triangleFree ht v
    have bound := deletion_count sub (m := 6) (fun x _ =>
      (Finset.card_le_card (show H.filter (G.Adj x) ⊆ G.neighborFinset x from
        fun _ hx => (G.mem_neighborFinset ..).mpr (Finset.mem_filter.mp hx).2)).trans
        (Nat.le_of_lt_succ (G.degree_lt_of_cliqueFree_three ht hi x)))
    rw [independent_count hind, Finset.card_sdiff_of_subset sub] at bound
    omega
  have eq := Finset.sum_congr (f := fun x => G.degree x) (g := fun _ => 5) (s₁ := H) rfl five
  rw [Finset.sum_const, smul_eq_mul] at eq
  have hH : H.card = 8 := by omega
  have deg (x) (hx : x ∈ H) : (H.filter (G.Adj x)).card ≤ 5 := by
    rw [← five x hx, ← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card (fun _ hy =>
      (G.mem_neighborFinset ..).mpr (Finset.mem_filter.mp hy).2)
  obtain ⟨B, sub, hb, cb, eb⟩ := dense_eight ht hH deg (by omega)
  have sb := split_degrees G B H
  rw [Finset.sum_congr rfl (fun x hx => five x (sub hx)), Finset.sum_const, smul_eq_mul] at sb
  have dis : Disjoint B Hᶜ := Finset.disjoint_left.mpr fun x hx hy =>
    Finset.mem_compl.mp hy (sub hx)
  rcases cb with cb | cb
  · have ord : OrderBound 3 9 :=
      fun _ h i => _root_.SimpleGraph.card_lt_nine_of_cliqueFree_three_four h i
    have := count_cut ord ht hi hb dis (by omega)
    omega
  · have ord : OrderBound 2 6 :=
      fun _ h i => _root_.SimpleGraph.card_lt_six_of_cliqueFree_three_three h i
    have := count_cut ord ht hi hb dis (by omega)
    omega


/-- Every triangle-free graph on twenty vertices with no independent seven-set and at most 44
edges admits a labeling by some matrix in `c20`. -/
theorem classify20 : RamseyThreeSeven.Certificate.BoundClass 6 20 44
    RamseyThreeSeven.Certificate.ThreeNine.c20 := by
  intro V _ _ G _ hn ht hi he
  let _ : Nonempty V := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
  have hs := RamseyThreeSeven.Certificate.min_sum (G := G)
  rw [hn] at hs
  have hm := minimum20 hn ht hi he
  by_cases h3 : G.degree u = 3
  · obtain ⟨ha, hb⟩ := core_data ht hi u
    have cn : Fintype.card (Gᶜ.neighborFinset u) = 16 := by rw [core_size, hn, h3]
    have hc := classify16 _ cn ha hb (cubic20 hn ht hi he u h3)
    exact raiseClass ht hi he u h3 hm hc RamseyThreeSeven.Certificate.ThreeNine.steps16To20
  have h4 : G.degree u = 4 := by have := hm u; omega
  have hl (x : V) : 4 ≤ G.degree x := by have := G.minDegree_le_degree x; omega
  obtain ⟨v, hv, hc⟩ := four_root hn ht hi he hl h4
  obtain ⟨ha, hb⟩ := core_data ht hi v
  have cn : Fintype.card (Gᶜ.neighborFinset v) = 15 := by rw [core_size, hn, hv]
  exact raiseClass ht hi he v hv hl (classify15 _ cn ha hb hc)
    RamseyThreeSeven.Certificate.ThreeNine.steps15To20

/-- A triangle-free graph on twenty vertices with no independent seven-set has at least
44 edges, by `classify20` and the edge counts of its representatives. -/
theorem edges20 : EdgeBound 6 20 44 := by
  intro V _ _ G _ hn ht hi
  by_contra! h
  obtain ⟨r, hr, ⟨L⟩⟩ := classify20 G hn ht hi h.le
  have := RamseyThreeSeven.Certificate.ThreeNine.arcs20 r hr
  have := L.twiceEdges
  omega

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
