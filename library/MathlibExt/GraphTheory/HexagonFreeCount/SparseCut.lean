/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HexagonFreeCount.Layers

/-!
# Sparse cuts in hexagon-free graphs

Peeling low-degree vertices leaves a core with large degrees in both parts. Three successive
layers in that core bound the product of the degree thresholds.
-/

public section

open Finset SimpleGraph
namespace MathlibExt.GraphTheory.HexagonFreeCount

private theorem core_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (free : (cycleGraph 6).Free G) (X Y : Finset V) (sep : Disjoint X Y) {a b : ℕ}
    (nonempty : X.Nonempty) (left : ∀ x ∈ X, a + 3 < (Y.bipartiteAbove G.Adj x).card)
    (right : ∀ y ∈ Y, b + 2 < (X.bipartiteBelow G.Adj y).card) : a * a * b ≤ 4 * Y.card := by
  classical
  obtain ⟨o, ho⟩ := nonempty
  let S := Y.bipartiteAbove G.Adj o
  let T := X.filter fun x => x ≠ o ∧ ∃ p ∈ S, G.Adj p x
  let U := Y \ S
  have sY : S ⊆ Y := filter_subset ..
  have tX : T ⊆ X := filter_subset ..
  have uY : U ⊆ Y := sdiff_subset
  have st : Disjoint S T := sep.symm.mono sY tX
  have su : Disjoint S U := disjoint_left.mpr fun _ hs hu => (mem_sdiff.mp hu).2 hs
  have tu : Disjoint T U := sep.mono tX uY
  have rootT : o ∉ T := fun h => (mem_filter.mp h).2.1 rfl
  have rootU : o ∉ U := fun h => disjoint_left.mp sep ho (uY h)
  have rootS : ∀ x ∈ S, G.Adj o x := fun _ hx => (mem_filter.mp hx).2
  have par : ∀ x ∈ T, ∃ p ∈ S, G.Adj p x := fun _ hx => (mem_filter.mp hx).2.2
  obtain ⟨stBound, tuBound⟩ := layer_edge_bounds free rootT rootU st su tu rootS par
  have bigS : a ≤ S.card := by have hd := left o ho; change a + 3 < S.card at hd; omega
  have degS (p) (hp : p ∈ S) : b + 1 ≤ (T.bipartiteAbove G.Adj p).card := by
    have inc : X.bipartiteBelow G.Adj p ⊆ insert o (T.bipartiteAbove G.Adj p) := by
      intro x hx
      obtain ⟨hxX, hxp⟩ := (mem_bipartiteBelow _).mp hx
      by_cases he : x = o
      · simp [he]
      · apply mem_insert_of_mem
        exact (mem_bipartiteAbove _).mpr ⟨mem_filter.mpr ⟨hxX, he, p, hp, hxp.symm⟩, hxp.symm⟩
    have hcard := (card_le_card inc).trans (card_insert_le ..)
    have hd := right p (sY hp)
    omega
  have sb : b * S.card ≤ 2 * T.card := by
    have hh := sum_le_sum degS
    simp only [sum_const, nsmul_eq_mul] at hh
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ b] at hh
    simp only [Nat.cast_id] at hh
    omega
  have degT (x) (hx : x ∈ T) : a + 3 ≤ (S.bipartiteBelow G.Adj x).card +
      (U.bipartiteAbove G.Adj x).card := by
    have inc : Y.bipartiteAbove G.Adj x ⊆ S.bipartiteBelow G.Adj x ∪ U.bipartiteAbove G.Adj x := by
      intro y hy
      obtain ⟨hyY, hxy⟩ := (mem_bipartiteAbove _).mp hy
      by_cases hyS : y ∈ S
      · exact mem_union_left _ ((mem_bipartiteBelow _).mpr ⟨hyS, hxy.symm⟩)
      · exact mem_union_right _ ((mem_bipartiteAbove _).mpr ⟨mem_sdiff.mpr ⟨hyY, hyS⟩, hxy⟩)
    exact (left x (tX hx)).le.trans ((card_le_card inc).trans (card_union_le ..))
  have at' : a * T.card ≤ 2 * Y.card := by
    have hh := sum_le_sum degT
    rw [sum_const, nsmul_eq_mul, Nat.mul_add, Nat.mul_comm _ a, sum_add_distrib,
      ← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at hh
    simp only [Nat.cast_id] at hh
    have htot : U.card + S.card = Y.card := card_sdiff_add_card_eq_card sY
    omega
  calc
    a * a * b ≤ a * (b * S.card) := by rw [Nat.mul_right_comm, Nat.mul_assoc]; gcongr
    _ ≤ a * (2 * T.card) := Nat.mul_le_mul_left _ sb
    _ = 2 * (a * T.card) := by ac_rfl
    _ ≤ 2 * (2 * Y.card) := Nat.mul_le_mul_left _ at'
    _ = _ := by omega

/-- **Bipartite cut bound from hexagon exclusion.** Let $S,T$ be disjoint finite sets of vertices
in a hexagon-free graph. For natural numbers $a,b$ satisfying $4|T|<a^2 b$, the number of edges
between the parts is at most $(a+3)|S|+(b+2)|T|$. -/
theorem sparse_cut {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (free : (cycleGraph 6).Free G) {s t : Finset V} (sep : Disjoint s t) {a b : ℕ}
    (h : 4 * t.card < a * a * b) :
    (∑ x ∈ s, (t.bipartiteAbove G.Adj x).card) ≤ (a + 3) * s.card + (b + 2) * t.card := by
  by_contra! big
  obtain ⟨X, hX, Y, hY, hn, h₁, h₂⟩ := HexagonPeeling.min_core G.Adj (a + 3) (b + 2) s t big
  have h' := core_bound free X Y (sep.mono hX hY) hn h₁ h₂
  exact (not_lt_of_ge (h'.trans (Nat.mul_le_mul_left 4 (card_le_card hY)))) h

end MathlibExt.GraphTheory.HexagonFreeCount
