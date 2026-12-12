/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.RamificationInertia.UnramifiedMonogenicDerivative

/-!
# Tests for finite unramified extensions being monogenic with invertible derivative

The generator's derivative is not in the maximal ideal, and the minimal polynomial has
nonvanishing derivative at the generator; the base need not be complete.
-/

open IsLocalRing Polynomial IntermediateField

variable {A K Ω : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] {E : IntermediateField K Ω}
  [IsDiscreteValuationRing (integralClosure A E)] [Module.Finite A (integralClosure A E)]

/-- The derivative at the generator lies outside the maximal ideal. -/
example (hE : IsFiniteUnramified A E) :
    ∃ β : integralClosure A E, Algebra.adjoin A {β} = ⊤ ∧
      aeval β (derivative (minpoly A β)) ∉ maximalIdeal (integralClosure A E) := by
  obtain ⟨β, hβ, hu⟩ := hE.exists_adjoin_eq_top_isUnit_aeval_derivative
  exact ⟨β, hβ, (mem_maximalIdeal _).not.mpr (not_not.mpr hu)⟩

/-- The derivative at the generator is nonzero. -/
example (hE : IsFiniteUnramified A E) :
    ∃ β : integralClosure A E, Algebra.adjoin A {β} = ⊤ ∧
      aeval β (derivative (minpoly A β)) ≠ 0 := by
  obtain ⟨β, hβ, hu⟩ := hE.exists_adjoin_eq_top_isUnit_aeval_derivative
  exact ⟨β, hβ, hu.ne_zero⟩
