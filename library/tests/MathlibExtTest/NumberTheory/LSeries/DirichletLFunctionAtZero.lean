/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import MathlibExt.NumberTheory.LSeries.DirichletLFunctionAtZero

/-! # The value and derivative of the Dirichlet beta function at zero -/

open DirichletCharacter Finset

-- The non-unit 2 contributes nothing, and the last residue 3 contributes with a minus sign.
example :
    let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    LFunction χ 0 = 1 / 2 ∧
      HasDerivAt (LFunction χ)
        ((Real.log (Real.Gamma (1 / 4)) - Real.log (Real.Gamma (3 / 4)) - Real.log 2 : ℝ) : ℂ)
        0 := by
  intro χ
  have h₂ : χ 2 = 0 := by
    change Int.castRingHom ℂ (ZMod.χ₄ 2) = 0
    rw [show ZMod.χ₄ 2 = 0 by decide, map_zero]
  have h₃ : χ 3 = -1 := by
    change Int.castRingHom ℂ (ZMod.χ₄ 3) = -1
    rw [show ZMod.χ₄ 3 = -1 by decide, map_neg, map_one]
  have hχ : χ ≠ 1 := by
    refine MulChar.ne_one_iff.mpr ⟨-1, ?_⟩
    rw [show ((-1 : (ZMod 4)ˣ) : ZMod 4) = 3 by decide, h₃]
    norm_num
  obtain ⟨h₀, hd⟩ := LFunction_zero_and_deriv (by decide) χ hχ
  simp only [show Ico 1 4 = {1, 2, 3} by decide,
    sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    sum_pair (by decide : (2 : ℕ) ≠ 3), Nat.cast_one, Nat.cast_ofNat, map_one, h₂, h₃,
    zero_mul, mul_zero, one_mul, neg_one_mul, zero_add] at h₀ hd
  have hval : LFunction χ 0 = 1 / 2 := by rw [h₀]; norm_num
  refine ⟨hval, ?_⟩
  rw [hval, show Real.log 4 = 2 * Real.log 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num] at hd
  convert hd using 1
  push_cast
  ring
