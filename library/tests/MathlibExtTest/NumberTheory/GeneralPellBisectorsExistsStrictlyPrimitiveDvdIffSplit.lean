/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralPellBisectorsExistsStrictlyPrimitiveDvdIffSplit

open MetaMathlibExt

namespace MathlibExtTest.NumberTheory.GeneralPellBisectorsExistsStrictlyPrimitiveDvdIffSplit

/-- `7` splits in any quadratic field containing `√2`, via `3 ^ 2 - 2 * 1 ^ 2 = 7`. -/
theorem seven_splits_sqrt_two (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (s : K) (hs : s ^ 2 = (2 : ℤ)) :
    ((Ideal.span {(7 : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2 := by
  apply (exists_strictlyPrimitive_dvd_iff_split (2 : ℤ) (by norm_num)
    (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree K hK s hs 7 (by decide)
    (Or.inl (by norm_num))).mp
  exact ⟨3, 1, ⟨1, -1, by norm_num⟩, by norm_num⟩

/-- `2` splits in any quadratic field containing `√17`, via `1 ^ 2 - 17 * 1 ^ 2 = -16`. -/
theorem two_splits_sqrt_seventeen (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (s : K) (hs : s ^ 2 = (17 : ℤ)) :
    ((Ideal.span {(2 : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2 := by
  apply (exists_strictlyPrimitive_dvd_iff_split (17 : ℤ) (by norm_num)
    (Nat.prime_iff_prime_int.mp (by decide)).squarefree K hK s hs 2 Nat.prime_two
    (Or.inr (Or.inl (by decide)))).mp
  exact ⟨1, 1, isCoprime_one_left, by norm_num⟩

/-- `2` does not split in any quadratic field containing `√2`. -/
theorem two_notsplit_sqrt_two (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (s : K) (hs : s ^ 2 = (2 : ℤ)) :
    ((Ideal.span {(2 : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard ≠ 2 := by
  intro hsplit
  obtain ⟨x, y, hcop, hdvd⟩ := (exists_strictlyPrimitive_dvd_iff_split (2 : ℤ) (by norm_num)
    (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree K hK s hs 2 Nat.prime_two
    (Or.inr (Or.inr (by decide)))).mpr hsplit
  have h2x : (2 : ℤ) ∣ x := by
    have h2y2 : (2 : ℤ) ∣ 2 * y ^ 2 := ⟨y ^ 2, by ring⟩
    have h2x2 : (2 : ℤ) ∣ x ^ 2 := by
      have h := hdvd.add h2y2
      rwa [sub_add_cancel] at h
    exact (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2x2
  have h2dy : (2 : ℤ) ∣ 2 * y := ⟨y, by ring⟩
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : (2 : ℤ) ∣ 1 := by
    rw [← hab]
    exact (h2x.mul_left a).add (h2dy.mul_left b)
  norm_num at h1

end MathlibExtTest.NumberTheory.GeneralPellBisectorsExistsStrictlyPrimitiveDvdIffSplit
