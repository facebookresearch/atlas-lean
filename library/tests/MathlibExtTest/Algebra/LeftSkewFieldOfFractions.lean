/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.LeftSkewFieldOfFractions
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Rat.Cast.Defs

/-! # Tests for left skew fields of fractions and Ore's localization theorem -/

namespace MathlibExtTest.Algebra.LeftSkewFieldOfFractions

-- A division ring is a left skew field of fractions of itself.
example (K : Type*) [DivisionRing K] : IsLeftSkewFieldOfFractions (RingHom.id K) :=
  ⟨Function.injective_id, fun q => ⟨1, q, one_ne_zero, by simp⟩⟩

-- The rationals are a left skew field of fractions of the integers: `q = (den q)⁻¹ * num q`.
example : IsLeftSkewFieldOfFractions (Int.castRingHom ℚ) := by
  refine ⟨Int.cast_injective, fun q => ⟨q.den, q.num, by exact_mod_cast q.den_nz, ?_⟩⟩
  change q = ((q.den : ℤ) : ℚ)⁻¹ * (q.num : ℚ)
  rw [Int.cast_natCast, ← div_eq_inv_mul, Rat.num_div_den]

-- A commutative domain satisfies the left Ore condition (take `u = b` and `v = a`), so it has a
-- left skew field of fractions.
example (A : Type) [CommRing A] [IsDomain A] :
    ∃ (Q : Type) (_ : DivisionRing Q) (f : A →+* Q), IsLeftSkewFieldOfFractions f :=
  exists_isLeftSkewFieldOfFractions_iff.mpr fun a b ha hb => ⟨b, a, hb, ha, mul_comm b a⟩

-- Conversely, a left skew field of fractions gives the left Ore condition.
example (A : Type) [Ring A] [IsDomain A] (Q : Type) [DivisionRing Q] (f : A →+* Q)
    (hf : IsLeftSkewFieldOfFractions f) :
    ∀ a b : A, a ≠ 0 → b ≠ 0 → ∃ u v : A, u ≠ 0 ∧ v ≠ 0 ∧ u * a = v * b :=
  exists_isLeftSkewFieldOfFractions_iff.mp ⟨Q, inferInstance, f, hf⟩

-- Two left skew fields of fractions of the same domain are isomorphic over it.
example (A : Type) [Ring A] [IsDomain A] (Q₁ Q₂ : Type) [DivisionRing Q₁] [DivisionRing Q₂]
    (f₁ : A →+* Q₁) (f₂ : A →+* Q₂) (h₁ : IsLeftSkewFieldOfFractions f₁)
    (h₂ : IsLeftSkewFieldOfFractions f₂) : ∃ e : Q₁ ≃+* Q₂, ∀ a, e (f₁ a) = f₂ a :=
  h₁.exists_ringEquiv h₂

end MathlibExtTest.Algebra.LeftSkewFieldOfFractions
