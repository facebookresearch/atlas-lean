/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import MathlibExt.NumberTheory.LSeries.SiegelTheorem

/-! # Siegel's theorem -/

open DirichletCharacter

-- The usual form: primitive characters, and the absolute value of `L(1, χ)`.
example {ε : ℝ} (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 →
      c * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ := by
  obtain ⟨c, hc, h⟩ := exists_mul_rpow_le_LFunction_apply_one hε
  exact ⟨c, hc, fun q _ χ _ hχ hχ₂ ↦ (h q χ hχ hχ₂).2.trans (Complex.re_le_norm _)⟩

-- The values at one are positive, also for an imprimitive character: the character modulo four,
-- lifted to level twelve.
example :
    let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    0 < (χ.LFunction 1).re ∧ 0 < ((changeLevel (show 4 ∣ 12 by decide) χ).LFunction 1).re := by
  intro χ
  have hχ : χ ≠ 1 := by
    refine MulChar.ne_one_iff.mpr ⟨-1, ?_⟩
    change Int.castRingHom ℂ (ZMod.χ₄ ((-1 : (ZMod 4)ˣ) : ZMod 4)) ≠ 1
    rw [show ZMod.χ₄ ((-1 : (ZMod 4)ˣ) : ZMod 4) = -1 by decide, map_neg, map_one]
    norm_num
  have hχ₂ : χ ^ 2 = 1 := by
    rw [← MulChar.isQuadratic_iff_sq_eq_one]
    exact ZMod.isQuadratic_χ₄.comp _
  obtain ⟨c, hc, h⟩ := exists_mul_rpow_le_LFunction_apply_one one_pos
  have hpos (q : ℕ) [NeZero q] : 0 < c * (q : ℝ) ^ (-1 : ℝ) := by
    have : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    positivity
  refine ⟨(hpos 4).trans_le (h 4 χ hχ hχ₂).2, (hpos 12).trans_le (h 12 _ ?_ ?_).2⟩
  · rwa [Ne, changeLevel_eq_one_iff]
  · rw [← map_pow, hχ₂, map_one]

#print axioms exists_mul_rpow_le_LFunction_apply_one
