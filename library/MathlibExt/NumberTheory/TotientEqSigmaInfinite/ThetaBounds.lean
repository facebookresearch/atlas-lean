/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev's θ and residue classes modulo a prime
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

open Finset Real Filter

/-- Chebyshev's `θ(x) = ∑_{p ≤ x} log p` is at least `(15 / 16) x` for all large natural
numbers `x`. -/
theorem theta_lower :
    ∀ᶠ x : ℕ in atTop, (15 / 16 : ℝ) * x ≤ ∑ p ∈ (range (x + 1)).filter Nat.Prime, log p := by
  have h := Chebyshev.tendsto_theta_div_atTop.eventually_const_lt
    (show (15 / 16 : ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 0] with x hx hx0
  rw [← Nat.primesLE_eq_filter_range, ← Chebyshev.theta_eq_sum_primesLE_log]
  exact ((lt_div_iff₀ (Nat.cast_pos.mpr hx0)).mp hx).le

/-- For natural numbers `R`, `W`, suppose `r ∈ (R, 9 R / 8]` is prime and
`θ(R W) ≥ (15 / 16) R W`. If the count of primes `p ≤ r W`, `p ≡ -1 (mod r)`, multiplied by
`log (r W) / (r W)` is below `(3 / 4) / r`, then
`|θ(R W; r, -1) - θ(R W) / (r - 1)| ≥ (3 / 32) R W / r`. -/
theorem scarce_theta_gap {r R W : ℕ} (hr : r.Prime) (hRr : R < r) (hr9 : 8 * r ≤ 9 * R)
    (hθ : (15 / 16 : ℝ) * (R * W : ℕ) ≤ ∑ p ∈ (range (R * W + 1)).filter Nat.Prime, log p)
    (hs : (((range (r * W + 1)).filter fun p => p.Prime ∧ Nat.ModEq r p (r - 1)).card : ℝ) *
      log ((r * W : ℕ) : ℝ) / ((r * W : ℕ) : ℝ) < (3 / 4 : ℝ) / r) :
    (3 / 32 : ℝ) * (R * W : ℕ) / r ≤
      |∑ p ∈ (range (R * W + 1)).filter (fun p => p.Prime ∧ Nat.ModEq r p (r - 1)), log p -
        (∑ p ∈ (range (R * W + 1)).filter Nat.Prime, log p) / ((r : ℝ) - 1)| := by
  by_cases hW : W = 0
  · simp only [hW, mul_zero, Nat.cast_zero, zero_div, abs_nonneg]
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr.one_lt
  have hrW : 0 < ((r * W : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hr.pos (Nat.pos_of_ne_zero hW))
  let S (x : ℕ) := (range (x + 1)).filter fun p => p.Prime ∧ Nat.ModEq r p (r - 1)
  have hsmall : (∑ p ∈ S (R * W), log p) ≤ (27 / 32 : ℝ) * (R * W : ℕ) / r := by
    calc
      _ ≤ ∑ p ∈ S (r * W), log p := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact filter_subset_filter _ (range_mono (Nat.add_le_add_right
            (Nat.mul_le_mul_right W hRr.le) 1))
        · exact fun p _ _ => log_natCast_nonneg p
      _ ≤ ∑ _p ∈ S (r * W), log (r * W : ℕ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp, hprime, -⟩ := mem_filter.mp hp
        exact log_le_log (Nat.cast_pos.mpr hprime.pos)
          (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hp)))
      _ ≤ (3 / 4 : ℝ) / r * (r * W : ℕ) := by
        rw [sum_const, nsmul_eq_mul]
        exact ((div_lt_iff₀ hrW).mp hs).le
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
        have h9 : (8 : ℝ) * (r * W : ℕ) ≤ 9 * (R * W : ℕ) := by
          have h := Nat.mul_le_mul_right W hr9
          rw [Nat.mul_assoc, Nat.mul_assoc] at h
          exact_mod_cast h
        linarith
  have hlarge : (15 / 16 : ℝ) * (R * W : ℕ) / r ≤
      (∑ p ∈ (range (R * W + 1)).filter Nat.Prime, log p) / ((r : ℝ) - 1) := by
    exact (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hr1)
      (sub_le_self _ zero_le_one)).trans (div_le_div_of_nonneg_right hθ (sub_pos.mpr hr1).le)
  rw [abs_sub_comm]
  calc
    _ = (15 / 16 : ℝ) * (R * W : ℕ) / r - (27 / 32 : ℝ) * (R * W : ℕ) / r := by ring
    _ ≤ _ := (sub_le_sub hlarge hsmall).trans (le_abs_self _)

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
