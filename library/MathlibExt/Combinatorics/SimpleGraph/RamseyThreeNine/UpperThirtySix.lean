/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.TwentyOneVertexBound

/-!
# The upper bound at thirty-six vertices

The weighted obstruction rules out eighty edges in a triangle-free graph on twenty-seven
vertices with no independent eight-set. The resulting floor and the floors at orders
twenty-eight and twenty-nine give a strict affine inequality at every vertex of a
triangle-free graph on thirty-six vertices with no independent nine-set.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem impossible_core (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (hn : Fintype.card V = 27) (v : V) {d room : ℕ} {cs : List (Array ℕ)}
    (hd : G.degree v = d) (hc : RamseyThreeSeven.Certificate.InClass (Core G v) cs)
    (hbound : G.edgeFinset.card ≤ (Core G v).edgeFinset.card + G.degree v + room)
    (cert : ∀ r ∈ cs, RamseyThreeSeven.Certificate.ThreeNine.Blocked r d room) : False := by
  obtain ⟨r, hr, ⟨L⟩⟩ := hc
  refine (cert r hr).elim ht v hd (RamseyThreeSeven.Certificate.inAmbient G _ L).toLabels ?_ ?_
    (fun _ hs hI => cone_constraint ht hi v hs hI)
  · intro x hx
    have h := degreeBounds orderSix ht hi x
    have := RamseyThreeSeven.Certificate.size_row ht hx
    exact ⟨by omega, by omega⟩
  · have := RamseyThreeSeven.Certificate.row_budget ht v
    omega

-- Equality at eighty edges would force equality in one of the two classified cores.
omit [DecidableEq V] in
private theorem above_eighty (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (hn : Fintype.card V = 27) (he : G.edgeFinset.card = 80) : False := by
  classical
  have hcost (v : V) : 7 * G.degree v + 119 ≤
      2 * ((G.degree v) ^ 2 + (Core G v).edgeFinset.card) := by
    have h := degreeBounds orderSix ht hi v
    have hs := core_size G v
    obtain ⟨ha, hb⟩ := core_data ht hi v
    rcases (show G.degree v = 4 ∨ G.degree v = 5 ∨ G.degree v = 6 ∨ G.degree v = 7 by omega)
      with hd | hd | hd | hd
    · have cn : Fintype.card (Gᶜ.neighborFinset v) = 22 := by omega
      have : 59 ≤ (Core G v).edgeFinset.card := edgesSix 22 _ cn ha hb
      rw [hd]
      omega
    · have cn : Fintype.card (Gᶜ.neighborFinset v) = 21 := by omega
      have : 51 ≤ (Core G v).edgeFinset.card := edgesSix 21 _ cn ha hb
      by_cases hc : (Core G v).edgeFinset.card ≤ 51
      · exact False.elim (impossible_core (room := 24) ht hi hn v hd (classify21 _ cn ha hb hc)
          (by omega) RamseyThreeSeven.Certificate.ThreeNine.blocked21)
      rw [hd]
      omega
    · have cn : Fintype.card (Gᶜ.neighborFinset v) = 20 := by omega
      have : 44 ≤ (Core G v).edgeFinset.card := edgesSix 20 _ cn ha hb
      by_cases hc : (Core G v).edgeFinset.card ≤ 44
      · exact False.elim (impossible_core (room := 30) ht hi hn v hd (classify20 _ cn ha hb hc)
          (by omega) RamseyThreeSeven.Certificate.ThreeNine.blocked20)
      rw [hd]
      omega
    · have cn : Fintype.card (Gᶜ.neighborFinset v) = 19 := by omega
      have : 35 ≤ (Core G v).edgeFinset.card := edgesSix 19 _ cn ha hb
      rw [hd]
      omega
  have h := Finset.sum_le_sum (s := Finset.univ) fun v _ => hcost v
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_core ht,
    G.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, hn, he] at h
  omega

private def seven : ℕ → ℕ
  | 27 => 81
  | 28 => 90
  | 29 => 100
  | _ => 0

private theorem edgesSeven (n : ℕ) : EdgeBound 7 n (seven n) := by
  intro V _ _ G _ hn ht hi
  unfold seven
  split
  · have h := lift_bound (n := 27) (a := 4) (b := 56) (c := 80) orderSix edgesSix
      (by decide) (by omega) G hn ht hi
    by_contra! he
    exact above_eighty ht hi hn (by omega)
  · exact lift_bound (n := 28) (a := 6) (b := 51) (c := 90) orderSix edgesSix
      (by decide) (by omega) G hn ht hi
  · exact lift_bound (n := 29) (a := 5) (b := 65) (c := 100) orderSix edgesSix
      (by decide) (by omega) G hn ht hi
  · exact Nat.zero_le _

private theorem below_thirty : OrderBound 7 30 := by
  intro V _ G ht hi
  classical
  by_contra! hn
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have hx := degreeBounds orderSix ht hi x
  have hcard : Fintype.card V = 30 := by omega
  have hu := RamseyThreeSeven.Certificate.edge_upper ht hi
  have hc := affine_bound ht 0 108 fun v => by
    have h := degreeBounds orderSix ht hi v
    have hd : G.degree v = 7 := by omega
    have hs : Fintype.card (Gᶜ.neighborFinset v) = 22 := by rw [core_size, hcard, hd]
    obtain ⟨ha, hb⟩ := core_data ht hi v
    have : 59 ≤ (Core G v).edgeFinset.card := edgesSix 22 _ hs ha hb
    rw [hd]
    omega
  rw [hcard] at hu hc
  omega

/-- Every simple graph on 36 labeled vertices contains a triangle or has an independent
set of nine vertices. -/
theorem upper : _root_.SimpleGraph.classicalRamsey 3 9 36 := by
  classical
  intro G
  rw [← _root_.SimpleGraph.not_cliqueFree_iff_top_isContained,
    ← _root_.SimpleGraph.not_cliqueFree_iff_top_isContained]
  by_contra! hh
  obtain ⟨ht, hi⟩ := hh
  have hc := affine_bound ht 18 1 fun v => by
    have hd := degreeBounds below_thirty ht hi v
    have hs := core_size G v
    rw [Fintype.card_fin] at hd hs
    obtain ⟨ha, hb⟩ := core_data ht hi v
    rcases (show G.degree v = 6 ∨ G.degree v = 7 ∨ G.degree v = 8 by omega) with h | h | h
    · have cn : Fintype.card (Gᶜ.neighborFinset v) = 29 := by omega
      have : 100 ≤ (Core G v).edgeFinset.card := edgesSeven 29 _ cn ha hb
      rw [h]
      omega
    · have cn : Fintype.card (Gᶜ.neighborFinset v) = 28 := by omega
      have : 90 ≤ (Core G v).edgeFinset.card := edgesSeven 28 _ cn ha hb
      rw [h]
      omega
    · have cn : Fintype.card (Gᶜ.neighborFinset v) = 27 := by omega
      have : 81 ≤ (Core G v).edgeFinset.card := edgesSeven 27 _ cn ha hb
      rw [h]
      omega
  rw [Fintype.card_fin] at hc
  omega

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
