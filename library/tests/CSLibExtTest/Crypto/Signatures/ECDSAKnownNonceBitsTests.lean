/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Signatures.ECDSAKnownNonceBits

/-!
# Tests for the linear relation from known nonce bits

* A worked instance modulo `7`: key `a = 2`, signature `(s₁, s₂) = (4, 3)`, hash `h = 7` and
  nonce `k = 5`, so that `k s₂ ≡ h + a s₁ (mod 7)`. With `l = 1`, the known bit is `k₀ = 1`,
  `z = 2 < 7 / 2`, and `t = 3`, `u = 4` modulo `7` give `t a - u ≡ 2`.
-/

namespace Cslib.Crypto.Signatures.ECDSAKnownNonceBitsTests

open Cslib.Crypto.Signatures.ECDSA

local instance factPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

-- The values of `t` and `u` in the worked instance, computed modulo `7`, where `2⁻¹ = 4` and
-- `3⁻¹ = 5`.
example : (2 ^ 1 : ZMod 7)⁻¹ * ((4 : ℤ) : ZMod 7) * ((3 : ℤ) : ZMod 7)⁻¹ = 3 ∧
    (2 ^ 1 : ZMod 7)⁻¹ * (((1 : ℕ) : ZMod 7) - ((3 : ℤ) : ZMod 7)⁻¹ * ((7 : ℤ) : ZMod 7)) = 4 := by
  have h2 : (2 : ZMod 7)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
  have h3 : (3 : ZMod 7)⁻¹ = 5 := inv_eq_of_mul_eq_one_right (by decide)
  simp only [pow_one, Int.cast_ofNat, Nat.cast_one, h2, h3]
  decide

-- The theorem on the worked instance: `z = 2` satisfies the bound and the relation.
example : (2 : ℤ) ^ 1 ∣ (5 : ℤ) - (1 : ℕ) ∧ 0 ≤ (2 : ℤ) ∧ ((2 : ℤ) : ℝ) < (7 : ℕ) / 2 ^ 1 ∧
    ((2 : ℤ) : ZMod 7) = (2 ^ 1)⁻¹ * ((4 : ℤ) : ZMod 7) * ((3 : ℤ) : ZMod 7)⁻¹ * 2 -
      (2 ^ 1)⁻¹ * ((1 : ℕ) - ((3 : ℤ) : ZMod 7)⁻¹ * ((7 : ℤ) : ZMod 7)) :=
  known_nonce_low_bits_linear_relation (by decide) (by decide) 2 4 3 7 (by decide) (by decide)
    5 (by norm_num) (by norm_num) (by decide) 1 le_rfl 1 rfl 2 (by norm_num)

end Cslib.Crypto.Signatures.ECDSAKnownNonceBitsTests
