/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.FractionFieldContent
import Mathlib.Tactic.NormNum

/-! Tests of fraction field content over the integers. -/

open Polynomial

example (c : ℚ) : IsFractionFieldContent ℤ 0 c ↔ c = 0 := by
  have h : IsFractionFieldContent ℤ (0 : ℚ[X]) 0 := ⟨1, isPrimitive_one, by simp⟩
  simp [h.iff_exists_unit_mul]

example : IsFractionFieldContent ℤ (C (1 / 2 : ℚ) * X) (-1 / 2) := by
  have h : IsFractionFieldContent ℤ (C (1 / 2 : ℚ) * X) (1 / 2) :=
    ⟨X, monic_X.isPrimitive, by simp⟩
  exact h.iff_exists_unit_mul.mpr ⟨-1, by simp [neg_div]⟩

-- Two is a unit of the field but not of the base ring.
example : ¬ IsFractionFieldContent ℤ (1 : ℚ[X]) 2 := by
  have h : IsFractionFieldContent ℤ (1 : ℚ[X]) 1 := ⟨1, isPrimitive_one, by simp⟩
  rintro hd
  obtain ⟨u, hu⟩ := h.iff_exists_unit_mul.mp hd
  rcases Int.isUnit_iff.mp u.isUnit with h' | h' <;> norm_num [h'] at hu

#print axioms Polynomial.IsFractionFieldContent
#print axioms Polynomial.IsFractionFieldContent.iff_exists_unit_mul
