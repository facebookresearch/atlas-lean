/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Ideal.SymbolicPower
import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Tests for symbolic powers

Membership is tested in the localization, the zeroth symbolic power is the whole ring, the
ordinary power lies in the symbolic power, the symbolic power is the kernel of the map from `R` to
`R_P / Pⁿ R_P`, and in `ℤ` the positive symbolic powers of the zero ideal are zero. The first
symbolic power is `P`, and the zeroth is not primary.
-/

namespace Ideal.SymbolicPowerTests

variable {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]

example (n : ℕ) (r : R) : r ∈ P.symbolicPower n ↔
    algebraMap R (Localization.AtPrime P) r ∈ (P ^ n).map (algebraMap R (Localization.AtPrime P)) :=
  Iff.rfl

example : P.symbolicPower 0 = ⊤ := by
  simp [symbolicPower, map_top]

example (n : ℕ) : P ^ n ≤ P.symbolicPower n :=
  le_comap_map

example (n : ℕ) : P.symbolicPower n = RingHom.ker
    ((Quotient.mk ((P ^ n).map (algebraMap R (Localization.AtPrime P)))).comp
      (algebraMap R (Localization.AtPrime P))) := by
  rw [← RingHom.comap_ker, mk_ker]
  rfl

/-- In `ℤ` the zero ideal is prime, and its symbolic powers from the first on are zero, since the
localization map of `ℤ` at the zero ideal is injective. -/
example (n : ℕ) (hn : n ≠ 0) : (⊥ : Ideal ℤ).symbolicPower n = ⊥ := by
  have h : (⊥ : Ideal ℤ) ^ n = ⊥ := by rw [← zero_eq_bot, zero_pow hn]
  rw [symbolicPower, h, map_bot]
  refine comap_bot_of_injective _ (IsLocalization.injective (Localization.AtPrime (⊥ : Ideal ℤ))
    (M := (⊥ : Ideal ℤ).primeCompl) fun x hx ↦ mem_nonZeroDivisors_of_ne_zero ?_)
  simpa using hx

/-- The first symbolic power is the prime ideal itself. -/
example : P.symbolicPower 1 = P := by
  obtain ⟨h, h', -⟩ := isPrimary_symbolicPower_and_map_eq P one_ne_zero
  exact h'.antisymm (by simpa using h)

/-- The zeroth symbolic power is not primary, so the exponent in the theorem is positive. -/
example : ¬(P.symbolicPower 0).IsPrimary := fun h ↦ h.1 (by simp [symbolicPower, map_top])

end Ideal.SymbolicPowerTests
