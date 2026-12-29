/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarPrimeCountIsEquivalent

namespace MathlibExtTest.Combinatorics.Additive.MaxMinIndecomposabilityLunarPrimeCountIsEquivalent

open Filter MetaMathlibExt Topology

example :
    Tendsto
      (fun n : ℕ =>
        ({a : Fin n → Fin 2 | digitSeq a (n - 1) ≠ 0 ∧ IsLunarPrime 2 (digitSeq a)}.ncard : ℝ) /
          ((2 : ℝ) ^ n / 4))
      atTop (𝓝 1) := by
  have h := lunar_prime_count_isEquivalent (b := 2) (by decide)
  have hne : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ n / 4 ≠ 0 :=
    Eventually.of_forall fun _ => ne_of_gt (by positivity)
  apply (Asymptotics.isEquivalent_iff_tendsto_one hne).mp
  norm_num at h ⊢
  exact h

example :
    Tendsto
      (fun n : ℕ =>
        ({a : Fin n → Fin 3 | digitSeq a (n - 1) ≠ 0 ∧ IsLunarPrime 3 (digitSeq a)}.ncard : ℝ) /
          (4 * (3 : ℝ) ^ n / 9))
      atTop (𝓝 1) := by
  have h := lunar_prime_count_isEquivalent (b := 3) (by decide)
  have hne : ∀ᶠ n : ℕ in atTop, 4 * (3 : ℝ) ^ n / 9 ≠ 0 :=
    Eventually.of_forall fun _ => ne_of_gt (by positivity)
  apply (Asymptotics.isEquivalent_iff_tendsto_one hne).mp
  norm_num at h ⊢
  exact h

end MathlibExtTest.Combinatorics.Additive.MaxMinIndecomposabilityLunarPrimeCountIsEquivalent
