/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadraticImagQuadraticUnitsIsCyclicCard
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings

/-! Tests for `MetaMathlibExt.imagQuadratic_units_isCyclic_card`. -/

open MetaMathlibExt NumberField

section Cyclotomic

local instance (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  CyclotomicField.isCyclotomicExtension n ℚ

example : IsCyclic (𝓞 (CyclotomicField 4 ℚ))ˣ ∧
    Nat.card (𝓞 (CyclotomicField 4 ℚ))ˣ = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := IsCyclotomicExtension.Rat.isTotallyComplex (CyclotomicField 4 ℚ)
    (by decide : 2 < 4)
  have hd : discr (CyclotomicField 4 ℚ) = -4 :=
    (IsCyclotomicExtension.Rat.discr_prime_pow 2 2 (CyclotomicField 4 ℚ)).trans (by decide)
  have hK : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 :=
    (IsCyclotomicExtension.Rat.finrank 4 _).trans (by decide)
  simpa [hd] using imagQuadratic_units_isCyclic_card hK

example : IsCyclic (𝓞 (CyclotomicField 3 ℚ))ˣ ∧
    Nat.card (𝓞 (CyclotomicField 3 ℚ))ˣ = 6 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have := IsCyclotomicExtension.Rat.isTotallyComplex (CyclotomicField 3 ℚ)
    (by decide : 2 < 3)
  have hd : discr (CyclotomicField 3 ℚ) = -3 :=
    (IsCyclotomicExtension.Rat.discr_prime 3 (CyclotomicField 3 ℚ)).trans (by decide)
  have hK : Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 :=
    (IsCyclotomicExtension.Rat.finrank 3 _).trans (by decide)
  simpa [hd] using imagQuadratic_units_isCyclic_card hK

end Cyclotomic

example {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (h4 : discr K ≠ -4) (h3 : discr K ≠ -3)
    (u : (𝓞 K)ˣ) : u = 1 ∨ u = -1 := by
  have hc := (imagQuadratic_units_isCyclic_card hK).2
  rw [ite_eq_right h4, ite_eq_right h3] at hc
  have hu := pow_card_eq_one' (x := u)
  rw [hc] at hu
  have hv : (u : 𝓞 K) ^ 2 = 1 := by
    simpa using congrArg (Units.val : (𝓞 K)ˣ → 𝓞 K) hu
  rcases sq_eq_one_iff.mp hv with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext h)
