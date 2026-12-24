/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.GrangerCongruence
import CSLibExt.Languages.StaticAnalysis.SoundOptimalCompleteAbstractions

/-!
# Tests for the integer congruence domain
-/

open Cslib.AbstractInterpretation Cslib.AbstractInterpretation.GrangerCongruence

example (b x : ℤ) : x ∈ residue 0 b ↔ x = b := by simp [mem_residue, sub_eq_zero]

example : residue 1 0 = ⊤ := by
  apply AffineSubspace.ext
  simp [mem_residue]

example : residue 4 (-1) = residue 4 3 := residue_eq_iff.mpr (by decide)

example : residue 0 3 ⊔ residue 0 3 = residue 0 3 := residue_sup 0 0 3 3

example : residue 6 1 ⊔ residue 12 5 = residue 2 1 := residue_sup 6 12 1 5

example : residue 4 1 ⊓ residue 6 3 = residue 12 9 :=
  residue_inf (x := 9) (mem_residue.mpr (by decide)) (mem_residue.mpr (by decide))

example : residue 0 (-1) ⊓ residue 4 3 = residue 0 (-1) :=
  residue_inf (x := -1) (mem_residue.mpr (by decide)) (mem_residue.mpr (by decide))

example : residue 4 0 ⊓ residue 6 1 = ⊥ := by
  by_contra h
  exact (by decide : ¬ (Nat.gcd 4 6 : ℤ) ∣ 0 - 1) (residue_inf_ne_bot.mp h)

example : grangerCongruenceDomain.val ∅ = ⊥ := grangerCongruenceDomain.property.2.1

example : grangerCongruenceDomain.val {3, 9} = residue 6 3 := by
  obtain ⟨a, ha, hd⟩ := grangerCongruenceDomain.property.2.2 {3, 9} 3 (by simp)
  have h : a = 6 := by
    apply Nat.dvd_antisymm
    · exact (hd a).mp (dvd_refl a) 9 (by simp) 3 (by simp)
    · apply (hd 6).mpr
      intro x hx y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  rw [ha, h]

-- Instantiate the general abstraction predicates with the two maps of the insertion.
example (S : Set ℤ) : S ⊆ (grangerCongruenceDomain.val S : Set ℤ) := by
  let α := grangerCongruenceDomain.val
  obtain ⟨gi⟩ := grangerCongruenceDomain.property.1
  let γ : AffineSubspace ℤ ℤ →o Set ℤ := ⟨SetLike.coe, gi.gc.monotone_u⟩
  exact ((soundOptimalCompleteAbstractions _ _ _ _ α γ α γ).property.1.mp gi.gc).1 S
