/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.NumberTheory.ArithmeticFunction.DivisorCountRpowBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
# A uniform bound for the divisor count

For each real `u > 0` and all sufficiently large natural numbers `n`, every natural
number `m ≤ n³` has at most `nᵘ` positive divisors, with the count at zero taken as zero.
Apply the divisor bound with exponent `u / 4` and absorb its constant into `n^(u / 4)`.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open Filter Real

/-- For each real `u > 0`, eventually every natural `m ≤ n³` has divisor count
at most `nᵘ`, with the count at zero defined to be zero. -/
public theorem eventually_divisor_bound {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n ^ 3 → (m.divisors.card : ℝ) ≤ (n : ℝ) ^ u := by
  obtain ⟨C, h⟩ := MathlibExt.NumberTheory.ArithmeticFunction.card_divisors_le_rpow
    (show 0 < u / 4 by positivity)
  filter_upwards [eventually_gt_atTop 0, ((tendsto_rpow_atTop (show 0 < u / 4 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)] with n hn hC
  intro m hm
  have hn' : (0 : ℝ) < n := by positivity
  refine (h m).trans ?_
  calc
    _ ≤ (n : ℝ) ^ (u / 4) * ((n : ℝ) ^ 3) ^ (u / 4) :=
      mul_le_mul hC (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      rw [← rpow_natCast_mul hn'.le, ← rpow_add hn']
      congr 1
      push_cast
      ring

end MathlibExt.NumberTheory.BoundedTernary
