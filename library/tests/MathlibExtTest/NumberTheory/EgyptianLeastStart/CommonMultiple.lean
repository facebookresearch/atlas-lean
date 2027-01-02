/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLeastStart.CommonMultiple

/-!
# The two-primary contribution stays fixed across an odd prime power
-/

open MathlibExt.NumberTheory.EgyptianLeastStart

example {N : ℕ} (hN : 9 ≤ N) (h : modulus N 9 ≠ modulus N 8) :
    modulus N 9 / modulus N 8 = 3 ∧ ¬3 ∣ modulus N 9 / 9 := by
  obtain ⟨p, hp, _, ⟨k, hk⟩, he, hnd⟩ := modulus_change (u := 8) hN h
  have hd : 3 ∣ p ^ k := hk ▸ (by decide : 3 ∣ 8 + 1)
  have : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow hd)
  exact this.symm ▸ And.intro he hnd

example : 48 ∣ modulus 50 3 := by
  exact dyadic_mul_dvd_modulus (n := 3) (j := 4) (by decide)
    (dvd_lcmUpto (by decide) le_rfl) (by decide)
