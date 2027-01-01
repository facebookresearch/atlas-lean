/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.CoreCuts
public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.ExtensionData

/-!
# Core classifications for independence number at most five
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Let a finite triangle-free graph have independence number at most `k`, at most `cap` edges
and a root of minimum degree `d` whose core is labeled by `r`. If a list of entries certifies
the complete extension search into `cs` for `d` rows of sizes in `[d - 1, k)` with budget
`cap - (arcs r / 2 + d)`, then some matrix in `cs` labels the whole graph. -/
theorem fromCore {k d cap : ℕ} {r : Array ℕ} {cs : List (Array ℕ)}
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree (k + 1)) (he : G.edgeFinset.card ≤ cap)
    (v : V) (hd : G.degree v = d) (hm : ∀ y, d ≤ G.degree y)
    (L : RamseyThreeSeven.Certificate.Whole (Core G v) r)
    (ok : RamseyThreeSeven.Certificate.ThreeNine.Extension r k d
      (cap - (RamseyThreeSeven.Certificate.arcs r / 2 + d)) cs) :
    RamseyThreeSeven.Certificate.InClass G cs := by
  have sizes (x) (hx : x ∈ G.neighborFinset v) :
      let s := (Gᶜ.neighborFinset v).filter (G.Adj x)
      d - 1 ≤ s.card ∧ s.card < k := by
    have hh := RamseyThreeSeven.Certificate.size_row ht hx
    have hl := hm x
    have hu := G.degree_lt_of_cliqueFree_three ht hi x
    exact ⟨by omega, by omega⟩
  have budget := RamseyThreeSeven.Certificate.row_budget ht v
  have count := L.twiceEdges
  obtain ⟨w⟩ := ok.realize ht v hd hm (RamseyThreeSeven.Certificate.inAmbient G _ L).toLabels sizes
    (by omega) (fun _ h₁ h₂ => cone_constraint ht hi v h₁ h₂)
  exact RamseyThreeSeven.Certificate.present w

/-- Let a finite triangle-free graph have independence number at most `k`, at most `cap` edges
and a root of minimum degree `d` whose core admits a labeling in `ps`. Suppose each matrix `r`
in `ps` has a list of entries certifying the complete extension search into `cs` for `d` rows
of sizes in `[d - 1, k)` with budget `cap - (arcs r / 2 + d)`. Then some matrix in `cs` labels
the whole graph. -/
theorem raiseClass {k d cap : ℕ} {ps cs : List (Array ℕ)}
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree (k + 1)) (he : G.edgeFinset.card ≤ cap)
    (v : V) (hd : G.degree v = d) (hm : ∀ y, d ≤ G.degree y)
    (h : RamseyThreeSeven.Certificate.InClass (Core G v) ps)
    (ok : RamseyThreeSeven.Certificate.ThreeNine.Steps ps cs k d cap) :
    RamseyThreeSeven.Certificate.InClass G cs := by
  obtain ⟨r, hr, ⟨L⟩⟩ := h
  exact fromCore ht hi he v hd hm L (ok r hr)

/-- Every triangle-free graph of order thirteen with independence number at most four
and at most 26 edges has a representative in `c13`. -/
theorem classify13 : RamseyThreeSeven.Certificate.BoundClass 4 13 26
    RamseyThreeSeven.Certificate.ThreeNine.c13 := by
  intro V _ _ G _ hn ht hi he
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have reg (x : V) : G.degree x = 4 := by
    have := degree_four_bounds ht hi x
    omega
  have core : (Core G v).edgeFinset.card = 10 := by
    have h := delete_neighborhood_edges ht v
    simp only [reg, Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul] at h
    have hlo : 26 ≤ G.edgeFinset.card := table_four 13 G hn ht hi
    change (Core G v).edgeFinset.card + _ = _ at h
    omega
  obtain ⟨ht', hi'⟩ := core_data ht hi v
  have hs : Fintype.card (Gᶜ.neighborFinset v) = 8 := by rw [core_size, hn, reg]
  obtain ⟨r, hr, ⟨L⟩⟩ := RamseyThreeSeven.Certificate.class8 (Core G v) hs ht' hi' (by omega)
  exact fromCore ht hi he v (reg v) (fun x => (reg x).ge) L
    (RamseyThreeSeven.Certificate.ThreeNine.step8To13 r hr (by rw [← L.twiceEdges, core]))

-- Two neighbors of degree d would leave too many common non-neighbors.
private theorem core_le_twenty_one {d : ℕ} (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 6)
    (hn : Fintype.card V = 13 + d) (hd : d ≤ 3) (v : V) (hv : G.degree v = d)
    (hmin : ∀ x, d ≤ G.degree x) (he : G.edgeFinset.card ≤ d ^ 2 + d + 20) :
    (Core G v).edgeFinset.card ≤ 21 := by
  by_contra! hc
  have hh := cheapNeighbors ht v hv hmin 1
  have hpair : 1 < ((G.neighborFinset v).filter fun y => G.degree y < d + 1).card := by omega
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hpair
  obtain ⟨hx', hx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy', hy⟩ := Finset.mem_filter.mp hy
  obtain ⟨ha, hb, hsize⟩ := joint ht hi ((G.mem_neighborFinset ..).mp hx')
    ((G.mem_neighborFinset ..).mp hy') hne
  have h := _root_.SimpleGraph.card_lt_nine_of_cliqueFree_three_four ha hb
  change Fintype.card ↥(Gᶜ.neighborFinset x ∩ Gᶜ.neighborFinset y : Finset V) < 9 at h
  rw [Fintype.card_coe] at h
  omega

/-- Every triangle-free graph of order fifteen with independence number at most five
and at most 26 edges has a representative in `c15`. -/
theorem classify15 : RamseyThreeSeven.Certificate.BoundClass 5 15 26
    RamseyThreeSeven.Certificate.ThreeNine.c15 := by
  intro V _ _ G _ hn ht hi he
  have hmin (x) : 2 ≤ G.degree x := by
    have h := degreeBounds order_four ht hi x
    by_contra! hh
    have hd : G.degree x = 1 := by omega
    obtain ⟨ha, hb⟩ := core_data ht hi x
    have hs : Fintype.card (Gᶜ.neighborFinset x) = 13 := by rw [core_size, hn, hd]
    have hlo : 26 ≤ (Core G x).edgeFinset.card := table_four 13 _ hs ha hb
    have hc := coreCost ht x hd (fun y => by have := degreeBounds order_four ht hi y; omega)
    omega
  by_cases h2 : ∃ v, G.degree v = 2
  · obtain ⟨v, hv⟩ := h2
    have hlo := core_le_twenty_one (d := 2) ht hi hn (by decide) v hv hmin he
    obtain ⟨ha, hb⟩ := core_data ht hi v
    have hs : Fintype.card (Gᶜ.neighborFinset v) = 12 := by rw [core_size, hn, hv]
    exact raiseClass ht hi he v hv hmin (RamseyThreeSeven.Certificate.class12 _ hs ha hb hlo)
      RamseyThreeSeven.Certificate.ThreeNine.steps12To15
  push Not at h2
  have hm (v) : 3 ≤ G.degree v := by have := h2 v; have := hmin v; omega
  have sum := G.sum_degrees_eq_twice_card_edges
  obtain ⟨x, hx⟩ : ∃ x, G.degree x = 3 := by
    by_contra! h
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
      show 4 ≤ G.degree v from by have := h v; have := hm v; omega)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hn, sum] at hsum
    omega
  obtain ⟨y, hy⟩ : ∃ y, 3 < G.degree y := by
    by_contra! h
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => h v)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hn, sum] at hsum
    have hlo : 25 ≤ G.edgeFinset.card := edgesFiveSmall 15 G hn ht hi
    omega
  obtain ⟨v, z, hv, hvz, hz⟩ := touches_higher ht hi hm hx hy (by decide)
  obtain ⟨ha, hb⟩ := core_data ht hi v
  have hs : Fintype.card (Gᶜ.neighborFinset v) = 11 := by rw [core_size, hn, hv]
  have hc := extraCost (j := 1) ht hv hm hvz hz
  exact raiseClass ht hi he v hv hm (RamseyThreeSeven.Certificate.class11 _ hs ha hb (by omega))
    RamseyThreeSeven.Certificate.ThreeNine.steps11To15

/-- Every triangle-free graph of order sixteen with independence number at most five
and at most 33 edges has a representative in `c16`. At size 33 and minimum degree at least
three this uses `RamseyThreeSeven.Certificate.sixteen_class`. -/
theorem classify16 : RamseyThreeSeven.Certificate.BoundClass 5 16 33
    RamseyThreeSeven.Certificate.c16 := by
  intro V _ _ G _ hn ht hi he
  let _ : Nonempty V := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have hs := RamseyThreeSeven.Certificate.min_sum (G := G)
  rw [hn] at hs
  have hmin (x) : G.degree v ≤ G.degree x := hv.symm ▸ G.minDegree_le_degree x
  obtain ⟨ht', hi'⟩ := core_data ht hi v
  have hg := degreeBounds order_four ht hi v
  have cn := core_size G v
  by_cases h2 : G.degree v = 2
  · have hc := RamseyThreeSeven.Certificate.edge_upper ht' hi'
    change 2 * (Core G v).edgeFinset.card ≤ Fintype.card (Gᶜ.neighborFinset v) * 4 at hc
    refine raiseClass ht hi he v h2 (h2 ▸ hmin) ?_
      RamseyThreeSeven.Certificate.ThreeNine.steps13To16
    apply classify13 _ (show Fintype.card (Gᶜ.neighborFinset v) = 13 by omega) ht' hi'
    omega
  have hl (x) : 3 ≤ G.degree x := by have := hmin x; omega
  by_cases h33 : G.edgeFinset.card = 33
  · exact RamseyThreeSeven.Certificate.sixteen_class hn ht hi h33 hl
      RamseyThreeSeven.Certificate.class11 RamseyThreeSeven.Certificate.class12
      RamseyThreeSeven.Certificate.step16p11 RamseyThreeSeven.Certificate.step16p12
  by_cases h3 : G.degree v = 3
  · have hcore := core_le_twenty_one (d := 3) ht hi hn (by decide) v h3 hl (by omega)
    refine RamseyThreeSeven.Certificate.step_from ht hi he v h3 hl ?_
      RamseyThreeSeven.Certificate.step16p12
    exact RamseyThreeSeven.Certificate.class12 _
      (show Fintype.card (Gᶜ.neighborFinset v) = 12 by omega) ht' hi' hcore
  have h4 : G.degree v = 4 := by omega
  have hc := coreCost ht v h4 (h4 ▸ hmin)
  refine RamseyThreeSeven.Certificate.step_from ht hi he v h4 hl ?_
    RamseyThreeSeven.Certificate.step16p11
  exact RamseyThreeSeven.Certificate.class11 _
    (show Fintype.card (Gᶜ.neighborFinset v) = 11 by omega) ht' hi' (by omega)

/-- Edge lower bounds through order seventeen for finite triangle-free graphs with independence
number at most five. -/
def five : ℕ → ℕ
  | 16 => 32
  | 17 => 40
  | n => fiveSmall n

/-- The bounds in `five` hold for finite triangle-free graphs with independence number at most
five. The order-sixteen bound uses `classify16`, and the order-seventeen bound is
`RamseyThreeSeven.Certificate.edge17`. -/
theorem edgesFive (n : ℕ) : EdgeBound 5 n (five n) := by
  intro V _ _ G _ hn ht hi
  unfold five
  split
  · by_contra! h
    obtain ⟨r, hr, ⟨L⟩⟩ := classify16 G hn ht hi (by omega)
    have := RamseyThreeSeven.Certificate.ThreeNine.arcs16 r hr
    have := L.twiceEdges
    omega
  · exact RamseyThreeSeven.Certificate.edge17 G hn ht hi
  · exact edgesFiveSmall _ G hn ht hi

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
