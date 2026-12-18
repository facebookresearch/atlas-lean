/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.RamificationInertia.MaximalUnramifiedIntegers

/-!
# Tests for the integral closure in the maximal unramified subextension
-/

open IntermediateField

variable {A K Ω : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [Algebra A Ω]
  [IsScalarTower A K Ω]
  (hD : ∀ E : IntermediateField K Ω, FiniteDimensional K E →
    IsDiscreteValuationRing (integralClosure A E))
  (hF : ∀ E : IntermediateField K Ω, FiniteDimensional K E →
    Module.Finite A (integralClosure A E))

include hD hF

/-- A uniformizer of `A` generates the maximal ideal of the integral closure of `A` in the
maximal unramified subextension. -/
example {ϖ : A} (hϖ : Irreducible ϖ) :
    letI := (maximalUnramifiedSubextension_integralClosure_properties hD hF hϖ).1
    IsLocalRing.maximalIdeal (integralClosure A (maximalUnramifiedSubextension A K Ω)) =
      Ideal.span {algebraMap A (integralClosure A (maximalUnramifiedSubextension A K Ω)) ϖ} := by
  have := (maximalUnramifiedSubextension_integralClosure_properties hD hF hϖ).1
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
    (maximalUnramifiedSubextension_integralClosure_properties hD hF hϖ).2

/-- Every nonzero element of the integral closure is associated to a power of the uniformizer
of `A`. -/
example {ϖ : A} (hϖ : Irreducible ϖ)
    {x : integralClosure A (maximalUnramifiedSubextension A K Ω)} (hx : x ≠ 0) :
    ∃ n : ℕ, Associated x
      (algebraMap A (integralClosure A (maximalUnramifiedSubextension A K Ω)) ϖ ^ n) := by
  have := (maximalUnramifiedSubextension_integralClosure_properties hD hF hϖ).1
  exact IsDiscreteValuationRing.associated_pow_irreducible hx
    (maximalUnramifiedSubextension_integralClosure_properties hD hF hϖ).2

/-- Elements of the maximal unramified subextension lie in finite unramified subfields. -/
example {x : Ω} (hx : x ∈ maximalUnramifiedSubextension A K Ω) :
    ∃ E : IntermediateField K Ω, IsFiniteUnramified A E ∧ x ∈ E :=
  exists_isFiniteUnramified_of_mem_maximalUnramifiedSubextension hD hF hx
