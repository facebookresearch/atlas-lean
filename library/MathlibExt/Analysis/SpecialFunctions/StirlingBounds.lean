/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Stirling bound for `k ^ k / k!`

Mathlib's `Stirling.le_factorial_stirling` gives `√(2πk) (k / e) ^ k ≤ k!`. Rearranged, it
bounds `k ^ k / k!` above by `e ^ k / √(2πk)` for `k ≥ 1`
(`Stirling.pow_div_factorial_le_exp_pow_div_sqrt`).
-/

@[expose] public section

namespace Stirling

/-- **A Stirling bound for `k ^ k / k!`.** For `k ≥ 1`,
`k ^ k / k! ≤ e ^ k / √(2πk)`, a rearrangement of `Stirling.le_factorial_stirling`. -/
theorem pow_div_factorial_le_exp_pow_div_sqrt (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤
      Real.exp 1 ^ k / Real.sqrt (2 * Real.pi * (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hstirling := Stirling.le_factorial_stirling k
  have hsqrt : 0 < Real.sqrt (2 * Real.pi * (k : ℝ)) := by
    apply Real.sqrt_pos.mpr
    exact mul_pos (by linarith [Real.pi_pos]) hkpos
  have hfactorial : 0 < (Nat.factorial k : ℝ) := by positivity
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hpow : (k : ℝ) ^ k = ((k : ℝ) / Real.exp 1) ^ k * Real.exp 1 ^ k := by
    rw [← mul_pow, div_mul_cancel₀ _ hexp.ne']
  have hmul : Real.sqrt (2 * Real.pi * (k : ℝ)) *
        ((k : ℝ) / Real.exp 1) ^ k * Real.exp 1 ^ k ≤
      (Nat.factorial k : ℝ) * Real.exp 1 ^ k :=
    mul_le_mul_of_nonneg_right hstirling (pow_nonneg hexp.le k)
  rw [div_le_iff₀ hfactorial, div_mul_eq_mul_div, le_div_iff₀ hsqrt, hpow]
  calc
    ((k : ℝ) / Real.exp 1) ^ k * Real.exp 1 ^ k *
        Real.sqrt (2 * Real.pi * (k : ℝ)) =
      Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
        Real.exp 1 ^ k := by ring
    _ ≤ (Nat.factorial k : ℝ) * Real.exp 1 ^ k := hmul
    _ = Real.exp 1 ^ k * (Nat.factorial k : ℝ) := by ring

end Stirling
