/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.UnitIntervalBijections

/-! # The reciprocal shift at endpoints, along its chain and off its chain -/

open Real Set

namespace UnitIntervalBijectionsTest

private lemma shift_zero : unitReciprocalShift 0 = 1 := by simp [unitReciprocalShift]
private lemma shift_one : unitReciprocalShift 1 = 1 / 2 := by norm_num [unitReciprocalShift]

example : unitReciprocalShift (1 / 2) = 1 / 3 := by norm_num [unitReciprocalShift]

-- An interior point not of the form 1/n is fixed rather than shifted.
example : unitReciprocalShift (2 / 3) = 2 / 3 := by
  have h : ⌊(2 / 3 : ℝ)⁻¹⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  rw [unitReciprocalShift, h]
  norm_num

-- The right endpoint 1 is the only preimage of 1/2 in the half-open source.
example : ∃! x : ℝ, x ∈ Ioc 0 1 ∧ unitReciprocalShift x = 1 / 2 := by
  have h1 : (1 : ℝ) ∈ Ioc 0 1 := by norm_num [mem_Ioc]
  exact ⟨1, ⟨h1, shift_one⟩, fun _ hx ↦
    bijOn_unitReciprocalShift_Ioc_Ioo.injOn hx.1 h1 (hx.2.trans shift_one.symm)⟩

-- Inserting zero into the source adds exactly the missing target point 1.
example {x : ℝ} (hx : x ∈ Icc 0 1) : unitReciprocalShift x = 1 ↔ x = 0 := by
  constructor
  · intro he
    exact bijOn_unitReciprocalShift_Icc_Ioc.injOn hx (by norm_num [mem_Icc]) (he.trans shift_zero.symm)
  · rintro rfl; exact shift_zero

-- After two shifts, 0 rather than 1 is the unique preimage of 1/2. Every open-interval
-- point has a preimage, not just the explicitly displayed reciprocal.
example : (unitReciprocalShift ∘ unitReciprocalShift) '' Icc 0 1 = Ioo 0 1 ∧
    ∃! x : ℝ, x ∈ Icc 0 1 ∧ (unitReciprocalShift ∘ unitReciprocalShift) x = 1 / 2 := by
  have hz : (0 : ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
  have hhalf : (unitReciprocalShift ∘ unitReciprocalShift) 0 = 1 / 2 := by
    simp only [Function.comp_apply, shift_zero, shift_one]
  exact ⟨bijOn_twice_unitReciprocalShift_Icc_Ioo.image_eq, 0, ⟨hz, hhalf⟩, fun _ hx ↦
    bijOn_twice_unitReciprocalShift_Icc_Ioo.injOn hx.1 hz (hx.2.trans hhalf.symm)⟩

end UnitIntervalBijectionsTest
