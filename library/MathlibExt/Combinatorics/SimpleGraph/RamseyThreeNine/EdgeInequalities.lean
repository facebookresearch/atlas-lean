/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound

/-!
# Edge bounds from neighborhood deletion

For finite triangle-free graphs, the first two tables lift affine bounds on smaller cores. A
neighbor of degree at least `d + j` raises the lower bound on the number of edges removed with
the closed neighborhood of a minimum-degree vertex of degree `d` to `d² + j`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

/-- A finite triangle-free graph with no independent seven-set has fewer than 23 vertices, by
`graphRamsey_three_seven`. -/
theorem orderSix : OrderBound 6 23 := by
  intro V _ G ht hi
  by_contra! h
  have ram : _root_.SimpleGraph.classicalRamsey 3 7 23 := by
    rw [← graphRamsey_three_seven, _root_.SimpleGraph.graphRamsey_eq_sInf]
    exact Nat.sInf_mem (s := {n | _root_.SimpleGraph.classicalRamsey 3 7 n})
      (MathlibExt.Combinatorics.RamseyErdosLowerBound.exists_classicalRamsey 3 7)
  let f := (Fin.castLEEmb h).trans (Fintype.equivFin V).symm.toEmbedding
  rcases ram (G.comap f) with h₃ | h₇
  · exact h₃.not_cliqueFree (ht.comap ⟨⟨⟨f, fun he => he⟩, f.injective⟩⟩)
  · apply h₇.not_cliqueFree
    apply hi.comap
    refine ⟨⟨⟨f, fun {a b} he => ?_⟩, f.injective⟩⟩
    exact (_root_.SimpleGraph.compl_adj ..).mpr
      ⟨f.injective.ne ((_root_.SimpleGraph.compl_adj ..).mp he).1,
        ((_root_.SimpleGraph.compl_adj ..).mp he).2⟩

/-- Edge lower bounds by order for finite triangle-free graphs with independence number at most
four. -/
def four : ℕ → ℕ
  | 8 => 4
  | 9 => 7
  | t => lb4 t

/-- The bounds in `four` hold for finite triangle-free graphs with independence number at most
four. At orders eight and nine they follow by `lift_bound` from `table_three`. -/
theorem edgesFour (n : ℕ) : EdgeBound 4 n (four n) := by
  have ord : OrderBound 3 9 :=
    fun _ h i => _root_.SimpleGraph.card_lt_nine_of_cliqueFree_three_four h i
  unfold four
  split
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 8) (a := 0) (b := 4) (c := 4) ord table_three
      (by decide) (by omega) G hn ht hi
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 9) (a := 0) (b := 7) (c := 7) ord table_three
      (by decide) (by omega) G hn ht hi
  · intro V _ _ G _ hn ht hi
    exact table_four _ G hn ht hi

/-- Edge lower bounds through order fifteen for finite triangle-free graphs with independence
number at most five. -/
def fiveSmall : ℕ → ℕ
  | 12 => 11
  | 13 => 15
  | 14 => 19
  | 15 => 25
  | _ => 0

/-- The bounds in `fiveSmall` hold for finite triangle-free graphs with independence number at
most five, by `lift_bound` applied to `edgesFour`. -/
theorem edgesFiveSmall (n : ℕ) : EdgeBound 5 n (fiveSmall n) := by
  unfold fiveSmall
  split
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 12) (a := 0) (b := 11) (c := 11) order_four edgesFour
      (by decide) (by omega) G hn ht hi
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 13) (a := 1) (b := 12) (c := 15) order_four edgesFour
      (by decide) (by omega) G hn ht hi
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 14) (a := 0) (b := 19) (c := 19) order_four edgesFour
      (by decide) (by omega) G hn ht hi
  · intro V _ _ G _ hn ht hi
    exact lift_bound (n := 15) (a := 1) (b := 21) (c := 25) order_four edgesFour
      (by decide) (by omega) G hn ht hi
  · intro _ _ _ _ _ _ _ _
    exact Nat.zero_le _

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {k m : ℕ}

/-- Suppose every finite triangle-free graph of independence number at most `k` has fewer than
`m` vertices. In a finite triangle-free graph of independence number at most `k + 1`, degrees
lie between the order minus `m` and `k + 1`, by `core_data`, `core_size` and
`SimpleGraph.degree_lt_of_cliqueFree_three`. -/
theorem degreeBounds (ord : OrderBound k m) (ht : G.CliqueFree 3)
    (hi : Gᶜ.CliqueFree (k + 2)) (v : V) :
    Fintype.card V - m ≤ G.degree v ∧ G.degree v ≤ k + 1 := by
  classical
  obtain ⟨ht', hi'⟩ := core_data ht hi v
  have h := ord (Core G v) ht' hi'
  change Fintype.card (Gᶜ.neighborFinset v) < m at h
  rw [core_size] at h
  have hu := G.degree_lt_of_cliqueFree_three ht hi v
  omega

variable [DecidableEq V]

/-- The core of a minimum-degree vertex of degree `d` in a finite triangle-free graph has at
most the total number of edges minus `d²` edges, in additive form. -/
theorem coreCost (ht : G.CliqueFree 3) (v : V) {d : ℕ}
    (hd : G.degree v = d) (hmin : ∀ x, d ≤ G.degree x) :
    (Core G v).edgeFinset.card + d ^ 2 ≤ G.edgeFinset.card := by
  have h := Finset.sum_le_sum (s := G.neighborFinset v) fun x _ => hmin x
  rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hd, smul_eq_mul, ← sq] at h
  exact (Nat.add_le_add_left h _).trans_eq (delete_neighborhood_edges ht v)

/-- For a minimum-degree vertex of degree `d` in a finite triangle-free graph, a neighbor of
degree at least `d + j` increases the deletion cost to at least `d² + j`. -/
theorem extraCost (ht : G.CliqueFree 3) {v x : V} {d j : ℕ} (hd : G.degree v = d)
    (hmin : ∀ y, d ≤ G.degree y) (hx : G.Adj v x) (hhigh : d + j ≤ G.degree x) :
    (Core G v).edgeFinset.card + (d ^ 2 + j) ≤ G.edgeFinset.card := by
  have h : ∑ y ∈ G.neighborFinset v, (d + if x = y then j else 0) ≤
      ∑ y ∈ G.neighborFinset v, G.degree y := by
    apply Finset.sum_le_sum
    intro y _
    split
    · subst y
      exact hhigh
    · exact hmin y
  rw [Finset.sum_add_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, hd,
    smul_eq_mul, ← sq] at h
  have h' : d ^ 2 + j ≤ ∑ y ∈ G.neighborFinset v, G.degree y := by simpa [hx] using h
  exact (Nat.add_le_add_left h' _).trans_eq (delete_neighborhood_edges ht v)

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
