/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HexagonFreeCount.SparseCut
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Powerset

/-!
# Degrees at large vertices

Every ordered pair of distinct vertices crosses the same number of labelled cuts. Summing the
asymmetric cut bound gives a bound for all edges starting in a chosen set of vertices.
-/

public section

open Finset SimpleGraph
namespace MathlibExt.GraphTheory.HexagonFreeCount

private theorem separating_count {V : Type*} [Fintype V] [DecidableEq V] {x y : V} (hne : x ≠ y) :
    (univ.filter fun c : Finset V => x ∈ c ∧ y ∉ c).card = 2 ^ (Fintype.card V - 2) := by
  have h : (univ.filter fun c : Finset V => x ∈ c ∧ y ∉ c) = Icc {x} (univ.erase y) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_Icc, singleton_subset_iff]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hx, fun z hz => mem_erase.mpr ⟨fun he => hy (he ▸ hz), mem_univ _⟩⟩
    · rintro ⟨hx, hle⟩
      exact ⟨hx, fun hy => (mem_erase.mp (hle hy)).1 rfl⟩
  rw [h, card_Icc_finset (by simpa using hne), card_erase_of_mem (mem_univ y), card_univ,
    card_singleton]
  congr 1

private abbrev cross {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (s t : Finset V) :=
  ∑ x ∈ s, (t.bipartiteAbove G.Adj x).card

private theorem expand_cross {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t c : Finset V) : cross G (s ∩ c) (t \ c) = ∑ x ∈ s, ∑ y ∈ t,
      if G.Adj x y then (if x ∈ c ∧ y ∉ c then 1 else 0) else 0 := by
  rw [cross, ← filter_mem_eq_inter, sum_filter]
  apply sum_congr rfl
  intro x hx
  by_cases hxc : x ∈ c
  · simp only [hxc, ↓reduceIte, true_and, bipartiteAbove, card_filter, sdiff_eq_filter, sum_filter]
    apply sum_congr rfl
    intro y hy
    split_ifs <;> rfl
  · simp [hxc]

private theorem total_cross {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : Finset V) :
    ∑ c : Finset V, cross G (s ∩ c) (t \ c) = 2 ^ (Fintype.card V - 2) * cross G s t := by
  simp_rw [expand_cross]
  rw [sum_comm]
  simp only [cross, mul_sum, bipartiteAbove, card_filter]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  by_cases hadj : G.Adj x y
  · simp only [hadj, ↓reduceIte, mul_one, ← card_filter]
    exact separating_count hadj.ne
  · simp [hadj]

private theorem degree_sum_bound {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (free : (cycleGraph 6).Free G) (s : Finset V) {a b : ℕ} (hn : 2 ≤ Fintype.card V)
    (hab : 4 * Fintype.card V < a * a * b) :
    ∑ x ∈ s, G.degree x ≤ 4 * ((a + 3) * s.card + (b + 2) * Fintype.card V) := by
  classical
  have cut (c : Finset V) : cross G (s ∩ c) (univ \ c) ≤
      (a + 3) * s.card + (b + 2) * Fintype.card V := by
    have sep : Disjoint (s ∩ c) (univ \ c) :=
      disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 (mem_inter.mp h₁).2
    apply (sparse_cut free sep (lt_of_le_of_lt (Nat.mul_le_mul_left 4 (card_le_univ _)) hab)).trans
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card inter_subset_left))
      (Nat.mul_le_mul_left _ (card_le_univ _))
  have h := sum_le_sum (s := univ) (fun c _ => cut c)
  rw [total_cross, sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_id,
    ← Nat.sub_add_cancel hn, pow_add] at h
  have hc : cross G s univ = ∑ x ∈ s, G.degree x := by
    simp only [cross, bipartiteAbove, ← G.card_neighborFinset_eq_degree,
      G.neighborFinset_eq_filter]
  rw [Nat.sub_add_cancel hn, hc, Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

/-- **Total degree of the high-degree vertices.** In a finite hexagon-free graph on $n\ge 2$
vertices, suppose $4n<a^2 b$. For any set of vertices of degree at least $8(a+3)$, the sum of
their degrees is at most $8(b+2)n$. -/
theorem high_degree_sum_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (free : (cycleGraph 6).Free G) (s : Finset V) {a b : ℕ} (hn : 2 ≤ Fintype.card V)
    (hab : 4 * Fintype.card V < a * a * b) (hs : ∀ x ∈ s, 8 * (a + 3) ≤ G.degree x) :
    ∑ x ∈ s, G.degree x ≤ 8 * ((b + 2) * Fintype.card V) := by
  have hlo := sum_le_sum hs
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm s.card, Nat.mul_assoc] at hlo
  have hhi := degree_sum_bound free s hn hab
  rw [Nat.mul_add] at hhi
  omega

open Classical in
/-- **Directed edges in a closed neighborhood.** These ordered adjacent pairs have both
vertices equal or adjacent to the center. -/
@[expose] noncomputable def ballEdges {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) :
    Finset (V × V) :=
  univ.filter fun p => G.Adj p.1 p.2 ∧ (w = p.1 ∨ G.Adj w p.1) ∧ (w = p.2 ∨ G.Adj w p.2)

open Classical in
/-- **Closed-neighborhood edge bound.** In a hexagon-free graph on at least two vertices the number
of directed edges in the closed neighborhood of a vertex is at most ten times its degree. -/
theorem ballEdges_bound {V : Type*} [Fintype V] {G : SimpleGraph V} (free : (cycleGraph 6).Free G)
    (hn : 2 ≤ Fintype.card V) (w : V) : (ballEdges G w).card ≤ 10 * G.degree w := by
  classical
  let s := G.neighborFinset w
  have hws : w ∉ s := by simp [s]
  have cut (c : Finset V) : cross G (s ∩ c) (s \ c) ≤ 2 * s.card := by
    have sep : Disjoint (s ∩ c) (s \ c) :=
      disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 (mem_inter.mp h₁).2
    have h₁ := HexagonPeeling.edge_bound _ _ (first_no_path (o := w) free
      (fun h => hws (mem_sdiff.mp h).1) sep
      (fun v hv => (G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1))
    have part := card_sdiff_add_card_inter s c
    change (∑ i ∈ s ∩ c, ((s \ c).bipartiteAbove G.Adj i).card) ≤ _
    omega
  have hh := sum_le_sum (s := univ) (fun c _ => cut c)
  rw [total_cross, sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_id] at hh
  have hp : 2 ^ Fintype.card V = 2 ^ (Fintype.card V - 2) * 4 := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add]
    rfl
  rw [hp, Nat.mul_assoc] at hh
  have hcut := Nat.le_of_mul_le_mul_left hh (Nat.pow_pos (by decide))
  let ne := (s ×ˢ s).filter fun p => G.Adj p.1 p.2
  have hne : ne.card = cross G s s := by
    simp only [ne, cross, bipartiteAbove, card_filter, sum_product]
  have cover : ballEdges G w ⊆ (ne ∪ ({w} ×ˢ s)) ∪ (s ×ˢ {w}) := by
    intro p hp'
    obtain ⟨hxy, h₁ | h₁, h₂ | h₂⟩ := (mem_filter.mp hp').2
    · exact (hxy.ne (h₁.symm.trans h₂)).elim
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨by simpa using h₁.symm,
        (G.mem_neighborFinset _ _).mpr h₂⟩))
    · exact mem_union_right _ (mem_product.mpr
        ⟨(G.mem_neighborFinset _ _).mpr h₁, by simpa using h₂.symm⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨(G.mem_neighborFinset _ _).mpr h₁,
          (G.mem_neighborFinset _ _).mpr h₂⟩, hxy⟩))
  have hu := (card_le_card cover).trans (card_union_le ..)
  have hv := card_union_le ne ({w} ×ˢ s)
  simp only [card_product, card_singleton, one_mul, mul_one, hne] at hu hv
  change _ ≤ 10 * s.card
  omega

end MathlibExt.GraphTheory.HexagonFreeCount
