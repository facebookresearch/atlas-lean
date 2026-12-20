/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterPMResidueMonotone
import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterPMResidueRemainders
import Mathlib.Data.Multiset.Replicate

namespace MetaMathlibExt

open Multiset

private theorem perimeterTwo : fixedPerimeterPartitions 2 =
    ({({2} : Multiset ℕ), {1, 1}} : Finset (Multiset ℕ)) := by
  ext s
  rw [mem_fixedPerimeterPartitions]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hpos, hper⟩
    have hne : s ≠ 0 := by rintro rfl; simp at hper
    obtain ⟨x, hx⟩ := exists_mem_of_ne_zero hne
    have hm := (hpos x hx).trans_le (le_sup hx)
    have hcard := card_pos.mpr hne
    by_cases hc : s.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.mp hc
      rw [sup_singleton, card_singleton] at hper
      rw [show x = 2 by omega]
      exact Or.inl rfl
    · have hc' : s.card = 2 := by omega
      have hsup : s.sup = 1 := by omega
      have hrepl := eq_replicate_card.mpr (fun y hy =>
        show y = 1 by have := hpos y hy; have := le_sup hy; omega)
      exact Or.inr (hrepl.trans (by rw [hc']; rfl))
  · rintro (rfl | rfl) <;> decide

private theorem perimeterThree : fixedPerimeterPartitions 3 =
    ({({3} : Multiset ℕ), {2, 1}, {2, 2}, {1, 1, 1}} : Finset (Multiset ℕ)) := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun s hs => ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> exact mem_fixedPerimeterPartitions.mpr (by decide)
  · rw [card_fixedPerimeterPartitions_three]
    decide

-- At residue ±2 modulo 5, the list changes from {2} to {3}, {2, 2}.
-- At perimeter three, tightening the residue restriction to modulus 6 loses {3}.
private theorem smallCounts : perimeterPMResidueCount 2 2 2 = 1 ∧
    perimeterPMResidueCount 2 2 3 = 2 ∧ perimeterPMResidueCount 3 2 3 = 1 := by
  rw [perimeterPMResidueCount_eq_card_filter_mod (d := 2) (a := 2) (n := 2) (by decide) (by decide),
    perimeterPMResidueCount_eq_card_filter_mod (d := 2) (a := 2) (n := 3) (by decide) (by decide),
    perimeterPMResidueCount_eq_card_filter_mod (d := 3) (a := 2) (n := 3) (by decide) (by decide),
    perimeterTwo, perimeterThree]
  decide

-- Both directions of monotonicity can be strict. This check does not use the shift theorem.
example : perimeterPMResidueCount 2 2 2 < perimeterPMResidueCount 2 2 3 ∧
    perimeterPMResidueCount 3 2 3 < perimeterPMResidueCount 2 2 3 := by
  obtain ⟨h22, h23, h33⟩ := smallCounts
  rw [h22, h23, h33]
  decide

example : perimeterPMResidueCount 2 2 3 ≤ perimeterPMResidueCount 2 2 4 ∧
    perimeterPMResidueCount 3 2 3 ≤ perimeterPMResidueCount 2 2 3 :=
  perimeterPMResidueCount_shift_inequalities (by decide) (by decide) (by decide) (by decide)

end MetaMathlibExt
