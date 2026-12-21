/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import all MathlibExt.Combinatorics.UniformCycleLengthSeries

/-! # Empty, divisible, and nondivisible cycle lengths -/

open MetaMathlibExt

example (σ : Equiv.Perm (Fin 4)) : ¬ IsRCyclePerm 3 4 σ := by
  intro h
  obtain ⟨k, hk, _⟩ := (rCyclePerm_witness (by decide : 2 ≤ 3) σ).mp h
  omega

example : PowerSeries.coeff 6 (PowerSeries.subst
    (PowerSeries.C ((((3 : ℕ) : ℚ))⁻¹) * PowerSeries.X ^ 3) (PowerSeries.exp ℚ)) = 1 / 18 := by
  rw [← rCyclePermCountEGF_eq_exp 3 (by decide), PowerSeries.coeff_mk]
  have h := rCyclePerm_card_mul 3 2 (by decide)
  rw [show 3 * 2 = 6 by decide, show 3 ^ 2 * (2 : ℕ).factorial = 18 by decide,
    show (6 : ℕ).factorial = 720 by decide] at h
  have hc : (Finset.univ.filter (IsRCyclePerm 3 6)).card = 40 := by omega
  rw [hc]
  norm_num [Nat.factorial]

example : (Finset.univ.filter (IsRCyclePerm 5 0)).card = 1 := by
  simpa using rCyclePerm_card_mul 5 0 (by decide)
