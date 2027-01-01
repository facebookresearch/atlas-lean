/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Powerset

/-! # Counting nontrivial splits and polygon diagonals

Choose one distinguished side-label of a polygon. The part of an unordered split that
avoids that label determines the split uniquely. It has at least two labels and is a proper
subset of the remaining labels exactly when both parts are nontrivial.
-/

@[expose] public section

namespace Finset

/-- For a finite set `s` in a type with decidable equality, the proper subsets of `s`
that contain at least two elements.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2, (3.1). -/
def properSubsetsOfCardAtLeastTwo {α : Type*} [DecidableEq α] (s : Finset α) :
    Finset (Finset α) :=
  s.powerset.filter fun t => 2 ≤ t.card ∧ t ≠ s

/-- If a finite set `s` in a type with decidable equality has at least two elements,
the number of its proper subsets of size at least two is `2 ^ s.card - s.card - 2`.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2, (3.1),
counting the part of a split opposite a distinguished label. -/
theorem card_properSubsetsOfCardAtLeastTwo {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : 2 ≤ s.card) : s.properSubsetsOfCardAtLeastTwo.card = 2 ^ s.card - s.card - 2 := by
  let excluded := insert s (insert ∅ (s.powersetCard 1))
  have hex : excluded ⊆ s.powerset := by
    intro t ht
    simp only [excluded, mem_insert, mem_powersetCard] at ht
    rcases ht with rfl | rfl | ⟨h, -⟩ <;> simp_all
  have heq : s.properSubsetsOfCardAtLeastTwo = s.powerset \ excluded := by
    ext t
    simp only [properSubsetsOfCardAtLeastTwo, mem_filter, mem_powerset, mem_sdiff, excluded,
      mem_insert, mem_powersetCard]
    have hz := @card_eq_zero α t
    grind
  have hs0 : s ≠ ∅ := (card_pos.mp (show 0 < s.card by omega)).ne_empty
  have hs1 : s ∉ insert ∅ (s.powersetCard 1) := by simp [hs0, show s.card ≠ 1 by omega]
  have h0 : ∅ ∉ s.powersetCard 1 := by simp
  rw [heq, card_sdiff_of_subset hex, card_powerset]
  simp only [excluded, card_insert_of_notMem hs1, card_insert_of_notMem h0, card_powersetCard,
    Nat.choose_one_right]
  omega

end Finset

namespace SimpleGraph

/-- For `n ≥ 3`, the unordered diagonals of an `n`-gon, i.e. the edges of the complement
of its boundary cycle on `Fin n`, number `n * (n - 3) / 2`.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2. -/
theorem card_edgeFinset_compl_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n)ᶜ.edgeFinset.card = n * (n - 3) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hd (v : Fin (m + 3)) : (cycleGraph (m + 3))ᶜ.degree v = m := by
    rw [degree_compl, Fintype.card_fin, cycleGraph_degree_three_le]
    omega
  have h := (cycleGraph (m + 3))ᶜ.sum_degrees_eq_twice_card_edges
  simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [show m + 3 - 3 = m by omega, h]
  omega

end SimpleGraph
