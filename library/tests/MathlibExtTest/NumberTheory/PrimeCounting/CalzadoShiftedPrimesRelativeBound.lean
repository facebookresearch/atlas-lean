/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.CalzadoShiftedPrimesRelativeBound
import Mathlib.Tactic.NormNum

open Classical Filter

-- Specialize to a negative shift and express the prime totient as ℓ − 1.
example : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ ℓ : ℕ, ℓ.Prime →
    (N : ℝ) ^ ((1 : ℝ) / 5) < ℓ → ℓ ≤ Real.sqrt N →
    (((Finset.range (N + 1)).filter (fun n : ℕ => n.Prime ∧ (ℓ : ℤ) ∣ (n : ℤ) - 2 ∧
        ∀ q : ℕ, q.Prime → (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 5) → ¬ (q : ℤ) ∣ (n : ℤ) - 2)).card : ℝ)
      ≤ C * (((Finset.range (N + 1)).filter (fun n : ℕ => n.Prime ∧
          ∀ q : ℕ, q.Prime → (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 5) →
            ¬ (q : ℤ) ∣ (n : ℤ) - 2)).card : ℝ) / ((ℓ : ℝ) - 1) := by
  obtain ⟨C, hC⟩ := MetaMathlibExt.calzado_shifted_primes_sifted_multiple_le_sifted (-2)
    ⟨-1, by norm_num⟩ (by norm_num)
  refine ⟨C, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hC] with N hN
  intro ℓ hp hlo hhi
  rw [Real.sqrt_eq_rpow] at hhi
  simpa only [Nat.floor_natCast, sub_eq_add_neg, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le, Nat.cast_one] using hN ℓ hp hlo hhi
