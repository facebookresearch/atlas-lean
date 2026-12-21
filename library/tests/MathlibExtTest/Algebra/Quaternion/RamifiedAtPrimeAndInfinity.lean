/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Quaternion.RamifiedAtPrimeAndInfinity

open scoped Quaternion
open QuaternionAlgebra

-- The classification includes the dyadic prime without a congruence assumption.
example : ∃ a b : ℚ, IsDefiniteRamifiedExactlyAt a b 2 :=
  (ramifiedAtPrimeAndInfinity Nat.prime_two).1.1

-- At 3, every presentation identifies with the explicit one.
example {a b : ℚ} (h : IsDefiniteRamifiedExactlyAt a b 3) :
    Nonempty (ℍ[ℚ,a,b] ≃ₐ[ℚ] ℍ[ℚ,-1,-3]) := by
  have H := ramifiedAtPrimeAndInfinity Nat.prime_three
  exact H.1.2 a b _ _ h (H.2.1 rfl).1

-- All four coordinates contribute, with the last two weighted by 3.
example (x : ℍ[ℚ,-1,-3]) (hx : x = ⟨1, 2, 3, 4⟩) : (x * star x).re = 80 := by
  rw [((ramifiedAtPrimeAndInfinity Nat.prime_three).2.1 rfl).2 x, hx]
  norm_num

-- No inclusion of the fractional ideal in the order is required.
example (Λ I : Submodule ℤ ℍ[ℚ,-1,-3]) (hΛ : IsMaximalOrder Λ) (hI : IsLeftIdeal Λ I) :
    IsMaximalOrder (rightOrder I) := by
  have H := ramifiedAtPrimeAndInfinity Nat.prime_three
  exact H.2.2 _ _ (H.2.1 rfl).1 Λ I hΛ hI
