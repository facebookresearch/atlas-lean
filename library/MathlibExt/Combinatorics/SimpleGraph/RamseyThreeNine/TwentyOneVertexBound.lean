/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.TwentyVertexBound

/-!
# Twenty-one vertices at the 51-edge cap

Consider a triangle-free graph on twenty-one vertices with no independent seven-set and
at most 51 edges. If each degree-four root leaves at least 34 edges, an affine degree estimate
bounds the number of degree-four vertices by seven. The neighbors of one of these vertices
then contain an independent set that can be enlarged across the cut.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem few_low (hn : Fintype.card V = 21) (ht : G.CliqueFree 3)
    (hi : Gᶜ.CliqueFree 7) (he : G.edgeFinset.card ≤ 51)
    (bad : ∀ v, G.degree v = 4 → 34 ≤ (Core G v).edgeFinset.card) :
    (Finset.univ.filter fun x => ¬ 4 < G.degree x).card ≤ 7 := by
  have pointwise (x : V) :
      (5 * G.degree x + 25) + 5 * (if ¬ 4 < G.degree x then 1 else 0) ≤
        (G.degree x) ^ 2 + (Core G x).edgeFinset.card := by
    have hl := minimum21 hn ht hi he x
    have hu := G.degree_lt_of_cliqueFree_three ht hi x
    have hs := core_size G x
    obtain ⟨ha, hb⟩ := core_data ht hi x
    rcases (show G.degree x = 4 ∨ G.degree x = 5 ∨ G.degree x = 6 by omega) with h | h | h
    · have := bad x h
      rw [h, ite_eq_left (by decide)]
      omega
    · have cn : Fintype.card (Gᶜ.neighborFinset x) = 15 := by omega
      have : 25 ≤ (Core G x).edgeFinset.card := edgesFive 15 _ cn ha hb
      rw [h, ite_eq_right (by decide)]
      omega
    · have cn : Fintype.card (Gᶜ.neighborFinset x) = 14 := by omega
      have : 19 ≤ (Core G x).edgeFinset.card := edgesFive 14 _ cn ha hb
      rw [h, ite_eq_right (by decide)]
      omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => pointwise x)
  rw [sum_core ht, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges, Finset.sum_const,
    Finset.card_univ, hn, smul_eq_mul, ← Finset.card_filter] at h
  omega

/-- Every triangle-free graph on twenty-one vertices with no independent seven-set and at most
51 edges admits a labeling by some matrix in `c21`. -/
theorem classify21 : RamseyThreeSeven.Certificate.BoundClass 6 21 51
    RamseyThreeSeven.Certificate.ThreeNine.c21 := by
  intro V _ _ G _ hn ht hi he
  have hm := minimum21 hn ht hi he
  obtain ⟨v, hv, hc⟩ : ∃ v, G.degree v = 4 ∧ (Core G v).edgeFinset.card ≤ 33 := by
    by_contra! bad
    let H := Finset.univ.filter (fun y => 4 < G.degree y)
    have few : Hᶜ.card ≤ 7 := by
      rw [show Hᶜ = Finset.univ.filter (fun x => ¬ 4 < G.degree x) from Finset.compl_filter _]
      exact few_low hn ht hi he bad
    have many : 14 ≤ H.card := by have := H.card_add_card_compl; omega
    have split (x) (hx : x ∈ Hᶜ) : 3 ≤ (Hᶜ.filter (G.Adj x)).card ∧
        (H.filter (G.Adj x)).card ≤ 1 := by
      have hx4 : G.degree x = 4 := by
        have hn' : ¬ 4 < G.degree x := fun h => Finset.mem_compl.mp hx
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have := hm x
        omega
      have := bad x hx4
      exact fourSplit ht hm hx4 (by omega)
    obtain ⟨x, hx⟩ : ∃ x, G.degree x = 4 := by
      by_contra! h
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
        show 5 ≤ G.degree v from by have := h v; have := hm v; omega)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hn,
        G.sum_degrees_eq_twice_card_edges] at hsum
      omega
    have hx' : x ∈ Hᶜ := by simp [H, hx]
    let A := Hᶜ.filter (G.Adj x)
    have sub : A ⊆ Hᶜ := Finset.filter_subset ..
    have ha : G.IsIndepSet A :=
      (G.isIndepSet_neighborSet_of_triangleFree ht x).mono fun _ h => (Finset.mem_filter.mp h).2
    have al : 3 ≤ A.card := (split _ hx').1
    have au : A.card ≤ 4 := by
      rw [← hx, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun _ h => (G.mem_neighborFinset ..).mpr (Finset.mem_filter.mp h).2
    have ac := count_le (s := A) (fun y hy => (split y (sub hy)).2)
    have dis : Disjoint A H := Finset.disjoint_left.mpr
      fun y hy => Finset.mem_compl.mp (sub hy)
    have bound := count_cut (l := 3) (m := 9)
      (fun _ h i => _root_.SimpleGraph.card_lt_nine_of_cliqueFree_three_four h i)
      ht hi ha dis (by omega)
    omega
  have cn : Fintype.card (Gᶜ.neighborFinset v) = 16 := by rw [core_size, hn, hv]
  obtain ⟨ha, hb⟩ := core_data ht hi v
  exact raiseClass ht hi he v hv hm (classify16 _ cn ha hb hc)
    RamseyThreeSeven.Certificate.ThreeNine.steps16To21

/-- Edge lower bounds at orders nineteen through twenty-two for finite triangle-free graphs
with independence number at most six. -/
def six : ℕ → ℕ
  | 20 => 44
  | 21 => 51
  | n => prelim n

/-- The bounds in `six` hold for finite triangle-free graphs with independence number at most
six, by `preliminary`, `edges20`, and the count for `classify21`. -/
theorem edgesSix (n : ℕ) : EdgeBound 6 n (six n) := by
  intro V _ _ G _ hn ht hi
  unfold six
  split
  · exact edges20 G hn ht hi
  · by_contra! h
    obtain ⟨r, hr, ⟨L⟩⟩ := classify21 G hn ht hi h.le
    have := RamseyThreeSeven.Certificate.ThreeNine.arcs21 r hr
    have := L.twiceEdges
    omega
  · exact preliminary _ G hn ht hi

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
