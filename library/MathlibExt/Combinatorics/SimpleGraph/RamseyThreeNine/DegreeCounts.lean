/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.SixVertexBound

/-!
# Low degrees at orders twenty and twenty-one

Consider triangle-free graphs with no independent seven-set. At order twenty with at most
44 edges, a degree-two vertex would have two degree-two neighbors with too many common
non-neighbors. At order twenty-one with at most 51 edges, a cubic vertex would force a
seventeen-vertex core with a degree below four.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

/-- Preliminary edge lower bounds for finite triangle-free graphs with independence number at
most six. -/
def prelim : ℕ → ℕ
  | 19 => 35
  | 20 => 42
  | 21 => 50
  | 22 => 59
  | _ => 0

/-- For finite triangle-free graphs with independence number at most six, the bounds in
`prelim` follow by `lift_bound` from `edgesFive`. -/
theorem preliminary (n : ℕ) : EdgeBound 6 n (prelim n) := by
  have ord : OrderBound 5 18 := fun _ h i => card_lt_eighteen h i
  unfold prelim
  split
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 19) (a := 1) (b := 31) (c := 35) ord edgesFive
      (by decide) (by omega) G hn ht hi
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 20) (a := 1) (b := 37) (c := 42) ord edgesFive
      (by decide) (by omega) G hn ht hi
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 21) (a := 2) (b := 40) (c := 50) ord edgesFive
      (by decide) (by omega) G hn ht hi
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 22) (a := 4) (b := 37) (c := 59) ord edgesFive
      (by decide) (by omega) G hn ht hi
  · intro _ _ _ _ _ _ _ _
    exact Nat.zero_le _

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a triangle-free graph of order twenty with at most 44 edges and no independent
seven-set, every vertex has degree at least three. -/
theorem minimum20 (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hi : Gᶜ.CliqueFree 7) (he : G.edgeFinset.card ≤ 44) (v : V) : 3 ≤ G.degree v := by
  classical
  have hm (x : V) : 2 ≤ G.degree x := by
    have := degreeBounds (k := 5) (m := 18) (fun _ => card_lt_eighteen) ht hi x
    omega
  by_contra! hlow
  have hv : G.degree v = 2 := by have := hm v; omega
  obtain ⟨ht', hi'⟩ := core_data ht hi v
  have hs : Fintype.card (Gᶜ.neighborFinset v) = 17 := by rw [core_size, hn, hv]
  have hlo : 40 ≤ (Core G v).edgeFinset.card := edgesFive 17 _ hs ht' hi'
  have hh := cheapNeighbors ht v hv hm 1
  have hl : 1 < ((G.neighborFinset v).filter fun y => G.degree y < 2 + 1).card := by omega
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hl
  obtain ⟨hx', hx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy', hy⟩ := Finset.mem_filter.mp hy
  obtain ⟨ha, hb, hc⟩ := joint ht hi ((G.mem_neighborFinset ..).mp hx')
    ((G.mem_neighborFinset ..).mp hy') hne
  have h := order_four _ ha hb
  change Fintype.card ↥(Gᶜ.neighborFinset x ∩ Gᶜ.neighborFinset y : Finset V) < 14 at h
  rw [Fintype.card_coe] at h
  omega

/-- In a triangle-free graph of order twenty-one with at most 51 edges and no independent
seven-set, every vertex has degree at least four. -/
theorem minimum21 (hn : Fintype.card V = 21) (ht : G.CliqueFree 3)
    (hi : Gᶜ.CliqueFree 7) (he : G.edgeFinset.card ≤ 51) (v : V) : 4 ≤ G.degree v := by
  classical
  have hm (x : V) : 3 ≤ G.degree x := by
    have := degreeBounds (k := 5) (m := 18) (fun _ => card_lt_eighteen) ht hi x
    omega
  by_contra! hlow
  have hv : G.degree v = 3 := by have := hm v; omega
  have hs (x : V) (hx : G.degree x = 3) : Fintype.card (Gᶜ.neighborFinset x) = 17 := by
    rw [core_size, hn, hx]
  obtain ⟨ht', hi'⟩ := core_data ht hi v
  have hlo : 40 ≤ (Core G v).edgeFinset.card := edgesFive 17 _ (hs v hv) ht' hi'
  have hh := cheapNeighbors ht v hv hm 1
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    (show 0 < ((G.neighborFinset v).filter fun y => G.degree y < 3 + 1).card by omega)
  obtain ⟨hx', hx⟩ := Finset.mem_filter.mp hx
  have hx3 : G.degree x = 3 := by have := hm x; omega
  have hh' := cheapNeighbors ht v hv hm 2
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card <
      ((G.neighborFinset v).filter fun y => G.degree y < 3 + 2).card by
      rw [Finset.card_singleton]; omega)
  obtain ⟨hy', hy⟩ := Finset.mem_filter.mp hy
  have hxy := G.isClique_compl.mpr (G.isIndepSet_neighborSet_of_triangleFree ht v)
    ((G.mem_neighborFinset ..).mp hx') ((G.mem_neighborFinset ..).mp hy')
    (Ne.symm (mt Finset.mem_singleton.mpr hyx))
  have hym := (Gᶜ.mem_neighborFinset ..).mpr hxy
  have hvn : v ∉ Gᶜ.neighborFinset x := fun h =>
    ((_root_.SimpleGraph.compl_adj ..).mp ((Gᶜ.mem_neighborFinset ..).mp h)).2
      ((G.mem_neighborFinset ..).mp hx').symm
  obtain ⟨ha, hb⟩ := core_data ht hi x
  have h4 := minimum_four_seventeen (hs x hx3) ha hb ⟨y, hym⟩
  have hl := degree_loss hym hvn ((G.mem_neighborFinset ..).mp hy').symm
  exact (show G.degree y ≤ 4 by omega).not_gt (h4.trans_lt hl)

/-- At order twenty and edge cap 44, a cubic root in a triangle-free graph with no
independent seven-set leaves at most 33 edges outside its closed neighborhood. -/
theorem cubic20 [DecidableEq V] (hn : Fintype.card V = 20) (ht : G.CliqueFree 3)
    (hi : Gᶜ.CliqueFree 7) (he : G.edgeFinset.card ≤ 44) (v : V) (hv : G.degree v = 3) :
    (Core G v).edgeFinset.card ≤ 33 := by
  have hm := minimum20 hn ht hi he
  by_contra! hc
  have hh := cheapNeighbors ht v hv hm 1
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp
    (show 1 < ((G.neighborFinset v).filter fun y => G.degree y < 3 + 1).card by omega)
  obtain ⟨hx', hx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy', hy⟩ := Finset.mem_filter.mp hy
  have hvx := (G.mem_neighborFinset ..).mp hx'
  have hvy := (G.mem_neighborFinset ..).mp hy'
  obtain ⟨ha, hb, hsize⟩ := joint ht hi hvx hvy hne
  obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x, y} : Finset V).card < (G.neighborFinset v).card by
      rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree, hv]; decide)
  have hvz := (G.mem_neighborFinset ..).mp hz
  have hind := G.isClique_compl.mpr (G.isIndepSet_neighborSet_of_triangleFree ht v)
  let s := Gᶜ.neighborFinset x ∩ Gᶜ.neighborFinset y
  have hzm : z ∈ s := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
    exact Finset.mem_inter.mpr ⟨(Gᶜ.mem_neighborFinset ..).mpr (hind hvx hvz (Ne.symm hz'.1)),
      (Gᶜ.mem_neighborFinset ..).mpr (hind hvy hvz (Ne.symm hz'.2))⟩
  have hvn : v ∉ s := fun h =>
    ((_root_.SimpleGraph.compl_adj ..).mp
      ((Gᶜ.mem_neighborFinset ..).mp (Finset.mem_inter.mp h).1)).2 hvx.symm
  have hdeg := (degree_four_bounds ha hb ⟨z, hzm⟩).1
  have lower := hdeg.trans_lt (degree_loss hzm hvn hvz.symm)
  change Fintype.card s - 9 < G.degree z at lower
  rw [Fintype.card_coe] at lower
  change Fintype.card V ≤ s.card + G.degree x + G.degree y + 1 at hsize
  have := extraCost (j := 2) ht hv hm hvz (by omega)
  omega

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
