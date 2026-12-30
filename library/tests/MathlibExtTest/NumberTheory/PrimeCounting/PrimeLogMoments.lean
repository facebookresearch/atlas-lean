/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.PrimeLogMoments

open Filter Real MetaMathlibExt.PrimeCounting

-- A constant weight recovers the first logarithmic prime sum with the sign of its offset.
example : ∃ C : ℝ, ∀ᶠ H : ℝ in atTop,
    |(∑ p ∈ Nat.primesLE ⌊exp H⌋₊, log p / p) - (H - eulerMascheroniConstant -
      ∑' p : Nat.Primes, log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))| ≤ C / H ^ 2 := by
  obtain ⟨C, _, h⟩ := weighted_estimate
  refine ⟨C, ?_⟩
  filter_upwards [h] with H hH
  have he := hH (fun _ => 1) (fun _ => 0) id 0 le_rfl (fun t _ => hasDerivAt_const t _)
    continuousOn_const (fun t _ => hasDerivAt_id t) (by simp)
  simpa [sub_eq_add_neg, add_assoc, div_eq_mul_inv] using he
