/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Tactic.Linarith

/-!
# Internal vertex covers of balanced cuts

Counting degrees on the union of two independent sets bounds the product of the sizes of
internal vertex covers in an equally divided regular graph. When two sets have no crossing
edges instead, the same degree count gives a lower bound for the size of their separator.
Two half-sets with few edges between them also determine a cut with few internal or crossing edges.
-/

open Finset

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem mass_univ [Fintype V] {d : ℕ} (hreg : ∀ v, G.degree v = d) (s : Finset V) :
    (G.interedges s univ).card = s.card * d := by
  rw [G.interedges_def, card_filter, sum_product]
  have hrow (x : V) : (∑ y : V, if G.Adj x y then 1 else 0) = d := by
    rw [← card_filter, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree, hreg]
  simp [hrow]

private theorem mass_comm (s t : Finset V) : (G.interedges s t).card = (G.interedges t s).card := by
  have hsym := G.symm
  exact Rel.card_interedges_comm s t

private theorem mass_union [DecidableEq V] (s t u : Finset V) (htu : Disjoint t u) :
    (G.interedges s (t ∪ u)).card = (G.interedges s t).card + (G.interedges s u).card := by
  rw [← card_union_of_disjoint (G.interedges_disjoint_right s htu)]
  congr 1
  ext x
  simp only [G.mem_interedges_iff, mem_union]
  tauto

private theorem mass_indep (s : Finset V) (hs : G.IsIndepSet (s : Set V)) :
    (G.interedges s s).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨hx, hy, hxy⟩ := G.mem_interedges_iff.mp he
  exact hs hx hy hxy.ne hxy

private theorem vertex_partition_degree_bound [Fintype V] [DecidableEq V] {d : ℕ}
    (hreg : ∀ v, G.degree v = d) {X Y : Finset V} (hXY : Disjoint X Y) :
    (X.card + Y.card) * d ≤ (G.interedges X X).card + (G.interedges Y Y).card +
      2 * (G.interedges X Y).card + (X ∪ Y)ᶜ.card * d := by
  let U := X ∪ Y
  have hi : (G.interedges U U).card = (G.interedges X X).card + (G.interedges Y Y).card +
      2 * (G.interedges X Y).card := by
    rw [mass_union G U X Y hXY, mass_comm G U X, mass_comm G U Y,
      mass_union G X X Y hXY, mass_union G Y X Y hXY, mass_comm G Y X]
    omega
  have hc := Finset.card_le_card
    (G.interedges_mono (s₂ := Uᶜ) (s₁ := Uᶜ) Subset.rfl (subset_univ U))
  rw [mass_univ G hreg, mass_comm G Uᶜ U] at hc
  have hs := mass_union G U U Uᶜ disjoint_compl_right
  rw [union_compl, mass_univ G hreg, hi] at hs
  have hsize : U.card = X.card + Y.card := Finset.card_union_of_disjoint hXY
  rw [hsize] at hs
  change _ ≤ _ + Uᶜ.card * d
  omega

/-- For disjoint independent sets in a regular graph, their combined degree is at most
twice the product of their sizes plus the combined degree outside their union. -/
public theorem indep_pair_degree_bound [Fintype V] [DecidableEq V] {d : ℕ}
    (hreg : ∀ v, G.degree v = d)
    {X Y : Finset V} (hXY : Disjoint X Y) (hx : G.IsIndepSet (X : Set V))
    (hy : G.IsIndepSet (Y : Set V)) :
    (X.card + Y.card) * d ≤ 2 * (X.card * Y.card) + (X ∪ Y)ᶜ.card * d := by
  have h := vertex_partition_degree_bound G hreg hXY
  rw [mass_indep G X hx, mass_indep G Y hy] at h
  have hup := G.card_interedges_le_mul X Y
  omega

/-- In an `(n+1)`-regular graph of order `2n`, if `A` has size `n` and `C` and `D` cover
all edges internal to `A` and its complement respectively, then `(|C|+1)(|D|+1) ≥ n+1`.

Source: [N. Draganić, P. Keevash and A. Müyesser, *Cyclic subsets in regular Dirac graphs*
(Lemma 3.9)][draganic2025cyclic]. -/
public theorem balanced_cover_product [Fintype V] [DecidableEq V] {n : ℕ}
    (hm : Fintype.card V = 2 * n) (hreg : ∀ v, G.degree v = n + 1)
    {A C D : Finset V} (hA : A.card = n)
    (hC : C ⊆ A) (hD : D ⊆ Aᶜ) (hx : G.IsIndepSet ((A \ C : Finset V) : Set V))
    (hy : G.IsIndepSet ((Aᶜ \ D : Finset V) : Set V)) : n + 1 ≤ (C.card + 1) * (D.card + 1) := by
  let X := A \ C
  let Y := Aᶜ \ D
  have hd : Disjoint X Y := disjoint_compl_right.mono (sdiff_subset) (sdiff_subset)
  have hX : X.card + C.card = n := (card_sdiff_add_card_eq_card hC).trans hA
  have hB : Aᶜ.card = n := by
    have h := card_add_card_compl A
    omega
  have hY : Y.card + D.card = n := (card_sdiff_add_card_eq_card hD).trans hB
  have hrest : (X ∪ Y)ᶜ.card = C.card + D.card := by
    have h := card_add_card_compl (X ∪ Y)
    rw [card_union_of_disjoint hd, hm] at h
    omega
  have bound := G.indep_pair_degree_bound hreg hd hx hy
  rw [hrest] at bound
  zify at bound hX hY ⊢
  rw [show (X.card : ℤ) = n - C.card by omega,
    show (Y.card : ℤ) = n - D.card by omega] at bound
  linarith only [bound]

private theorem separator_count {n x y k : ℕ} (hs : x + y + k = 2 * n) (hx : x ≤ n)
    (hy : y ≤ n) (h : (x + y) * (n + 1) ≤ x * x + y * y + k * (n + 1)) : n.sqrt ≤ k := by
  by_contra! hk
  have hsq := Nat.le_sqrt.mp (show k + 1 ≤ n.sqrt by omega)
  zify at hs hx hy h hsq
  have he : (k : ℤ) = 2 * n - x - y := by omega
  rw [he] at h hsq
  nlinarith only [h, hsq, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
    Int.natCast_nonneg n]

/-- Removing fewer than `⌊√n⌋` vertices from an `(n+1)`-regular graph of order `2n` cannot
separate the remaining vertices into two nonempty sets with no edge between them. -/
public theorem sqrt_le_card_separator_of_regular [Fintype V] [DecidableEq V] {n : ℕ}
    (hm : Fintype.card V = 2 * n) (hreg : ∀ z, G.degree z = n + 1) {X Y : Finset V}
    (hd : Disjoint X Y) (hx : X.Nonempty) (hy : Y.Nonempty)
    (hn : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) : n.sqrt ≤ (X ∪ Y)ᶜ.card := by
  have small (W : Finset V) (v : V) (hW : ∀ w ∈ W, ¬ G.Adj v w) : W.card ≤ n := by
    have hsub : G.neighborFinset v ⊆ Wᶜ := fun z hz ↦ mem_compl.mpr
      (fun h ↦ hW z h ((G.mem_neighborFinset v z).mp hz))
    have hh := card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hreg] at hh
    have ht := card_add_card_compl W
    omega
  obtain ⟨x, hX⟩ := hx
  obtain ⟨y, hY⟩ := hy
  have hsize := card_add_card_compl (X ∪ Y)
  rw [card_union_of_disjoint hd, hm] at hsize
  apply separator_count hsize (small X y (fun z hz h ↦ hn z hz y hY h.symm)) (small Y x (hn x hX))
  have zero : (G.interedges X Y).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨hl, hr, he⟩ := G.mem_interedges_iff.mp he
    exact hn _ hl _ hr he
  have hb := vertex_partition_degree_bound G hreg hd
  rw [zero] at hb
  have hxx := G.card_interedges_le_mul X X
  have hyy := G.card_interedges_le_mul Y Y
  omega

private theorem mass_union_le [DecidableEq V] (S T R : Finset V) :
    (G.interedges S (T ∪ R)).card ≤ (G.interedges S T).card + (G.interedges S R).card := by
  have he : G.interedges S (T ∪ R) = G.interedges S T ∪ G.interedges S R := by
    ext e
    simp only [G.mem_interedges_iff, mem_union]
    tauto
  rw [he]
  exact card_union_le ..

private theorem change_right_bound [DecidableEq V] (S T R : Finset V) :
    (G.interedges S T).card ≤ (G.interedges S R).card + S.card * (T \ R).card := by
  have sub : T ⊆ R ∪ (T \ R) := fun z hz ↦ by
    by_cases h : z ∈ R <;> simp [h, hz]
  have hm := card_le_card (G.interedges_mono (s₁ := S) Subset.rfl sub)
  exact hm.trans ((mass_union_le G S R (T \ R)).trans (Nat.add_le_add_left
    (G.card_interedges_le_mul S (T \ R)) _))

/-- Enlarging the two sides of an ordered rectangle adds at most one edge for each new pair
of vertices. The two sides may overlap. -/
public theorem card_interedges_le_of_enlargement {X A Y B : Finset V}
    (hx : X ⊆ A) (hy : Y ⊆ B) : (G.interedges A B).card ≤ (G.interedges X Y).card +
      B.card * (A.card - X.card) + X.card * (B.card - Y.card) := by
  classical
  have h₁ := change_right_bound G B A X
  rw [mass_comm G B A, mass_comm G B X, card_sdiff_of_subset hx] at h₁
  have h₂ := change_right_bound G X B Y
  rw [card_sdiff_of_subset hy] at h₂
  omega

/-- For two half-sets `X,Y` in an `(n+1)`-regular graph of order `2n`, either the ordered edge
count inside `X` or the crossing edge count of `X` is at most five times the `X,Y` edge count. -/
public theorem min_internal_crossing_le_five_mul [Fintype V] [DecidableEq V] {n : ℕ}
    (hm : Fintype.card V = 2 * n) (hreg : ∀ v, G.degree v = n + 1) (X Y : Finset V)
    (hX : X.card = n) (hY : Y.card = n) :
    min (G.interedges X X).card (G.interedges X Xᶜ).card ≤ 5 * (G.interedges X Y).card := by
  let I := X ∩ Y
  have hrest : Xᶜ \ Y = (X ∪ Y)ᶜ := by ext z; simp
  have hsz : (X ∪ Y)ᶜ.card = I.card := by
    have h := card_union_add_card_inter X Y
    have hh := card_add_card_compl (X ∪ Y)
    change _ = (X ∩ Y).card
    omega
  have hi := change_right_bound G I univ (X ∪ Y)
  rw [mass_univ G hreg, ← compl_eq_univ_sdiff, hsz] at hi
  have hu := mass_union_le G I X Y
  have hl : (G.interedges I X).card ≤ (G.interedges X Y).card := by
    rw [mass_comm G I X]
    exact card_le_card (G.interedges_mono Subset.rfl inter_subset_right)
  have hr : (G.interedges I Y).card ≤ (G.interedges X Y).card :=
    card_le_card (G.interedges_mono inter_subset_left Subset.rfl)
  have hd : I.card + (X \ Y).card = n := (card_inter_add_card_sdiff X Y).trans hX
  have hprod : I.card * (X \ Y).card ≤ 2 * (G.interedges X Y).card := by
    have hmul := congrArg (I.card * ·) hd
    nlinarith only [hi, hu, hl, hr, hmul]
  have ha := change_right_bound G X X Y
  have hb := change_right_bound G X Xᶜ Y
  rw [hX] at ha hb
  rw [hrest, hsz] at hb
  by_cases h : 2 * I.card ≤ n
  · apply (min_le_right ..).trans
    have hh := Nat.mul_le_mul_left I.card (show n ≤ 2 * (X \ Y).card by omega)
    nlinarith only [hh, hprod, hb]
  · apply (min_le_left ..).trans
    have hh := Nat.mul_le_mul_left (X \ Y).card (show n ≤ 2 * I.card by omega)
    nlinarith only [hh, hprod, ha]

end SimpleGraph
