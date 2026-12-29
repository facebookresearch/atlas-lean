/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CarmichaelPrimeOmegaSmoothShiftedPrimes
import Mathlib.Tactic.NormNum

-- The smoothness threshold is real, and the lower endpoint uses log y, not log (y ^ θ).
example : ∃ γ Y : ℝ, 0 < γ ∧ ∀ y : ℝ, Y < y →
    γ * y ^ (3 / 2 : ℝ) / Real.log (y ^ (3 / 2 : ℝ)) ≤
      ({q : ℕ | q.Prime ∧ y ^ (3 / 2 : ℝ) / Real.log y ≤ q ∧ (q : ℝ) ≤ y ^ (3 / 2 : ℝ) ∧
        ∀ p : ℕ, p.Prime → p ∣ q - 1 → (p : ℝ) ≤ y}.ncard : ℝ) :=
  MetaMathlibExt.exists_card_smooth_shifted_primes_ge _ (by norm_num [Set.mem_Ioo])
