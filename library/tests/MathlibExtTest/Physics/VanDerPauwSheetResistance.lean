/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.VanDerPauwSheetResistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Van der Pauw sheet resistance checks

1. With equal resistances `R`, the point `π * R / log 2` solves the van der Pauw equation.
2. With equal resistances, every positive solution is `π * R / log 2`.
3. With the resistances `1` and `2`, the unique solution lies strictly between the lower bound
   `π * 1 / log 2` and the upper bound `π * (1 + 2) / (2 * log 2)`.
-/

open Real

namespace MathlibExtTest.Physics.VanDerPauwSheetResistance

open WantedExt.Physics

-- 1. The value `π * R / log 2` solves the equation for equal resistances.
example {R : ℝ} (hR : 0 < R) :
    exp (-π * R / (π * R / log 2)) + exp (-π * R / (π * R / log 2)) = 1 := by
  have hlog : 0 < log 2 := Real.log_pos one_lt_two
  have h : -π * R / (π * R / log 2) = -log 2 := by
    field_simp
  rw [h, Real.exp_neg, Real.exp_log two_pos]
  norm_num

-- 2. Every positive solution for equal resistances is that value.
example {R Rs : ℝ} (hR : 0 < R) (hRs : 0 < Rs)
    (hF : exp (-π * R / Rs) + exp (-π * R / Rs) = 1) : Rs = π * R / log 2 :=
  ((vanDerPauw_sheetResistance hR hR).2.1 Rs hRs hF).2.2 rfl

-- 3. For unequal resistances both bounds are strict.
example : ∃ Rs : ℝ, 0 < Rs ∧ exp (-π * 1 / Rs) + exp (-π * 2 / Rs) = 1 ∧
    π * 1 / log 2 < Rs ∧ Rs < π * (1 + 2) / (2 * log 2) := by
  obtain ⟨⟨-, -, -, -, ⟨Rs, ⟨hRs, hF⟩, -⟩⟩, hup, hlow⟩ :=
    vanDerPauw_sheetResistance (R_A := 1) (R_B := 2) one_pos two_pos
  refine ⟨Rs, hRs, hF, ?_, ?_⟩
  · obtain ⟨hle, hiff⟩ := hlow Rs hRs hF
    rw [min_eq_left one_le_two] at hle hiff
    refine lt_of_le_of_ne hle fun h ↦ ?_
    have := hiff.1 h.symm
    norm_num at this
  · obtain ⟨hle, hiff, -⟩ := hup Rs hRs hF
    refine lt_of_le_of_ne hle fun h ↦ ?_
    have := hiff.1 h
    norm_num at this

end MathlibExtTest.Physics.VanDerPauwSheetResistance
