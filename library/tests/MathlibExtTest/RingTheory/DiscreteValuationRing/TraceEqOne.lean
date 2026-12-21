/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DiscreteValuationRing.TraceEqOne

open IsLocalRing
open scoped nonZeroDivisors

section TraceIdeal

variable (A K L B : Type*) [CommRing A] [CommRing B] [Field K] [Field L]
  [Algebra A B] [Algebra K L] [Algebra A K] [Algebra A L] [Algebra B L]
  [IsScalarTower A B L] [IsScalarTower A K L] [IsDomain A] [IsFractionRing A K]
  [IsFractionRing B L] [IsDiscreteValuationRing A] [IsDedekindDomain B]

example (j : ℤ)
    (hj : (((maximalIdeal A : FractionalIdeal A⁰ K) ^ j : FractionalIdeal A⁰ K) :
        Submodule A K) ≤
      Submodule.map ((Algebra.trace K L).restrictScalars A)
        (((1 : FractionalIdeal B⁰ L) : Submodule B L).restrictScalars A)) :
    ∃ x : L, Algebra.trace K L x = 1 ∧
      x ∈ ((Ideal.map (algebraMap A B) (maximalIdeal A) : Ideal B) : FractionalIdeal B⁰ L) ^
        (-j) :=
  IsDiscreteValuationRing.exists_trace_eq_one_mem_zpow_of_le_map_trace A K L B j hj

/-- The case `j = 0`: if the trace of `B` is all of `A`, there is an element of `B` of trace
one. -/
example
    (h : ((1 : FractionalIdeal A⁰ K) : Submodule A K) ≤
      Submodule.map ((Algebra.trace K L).restrictScalars A)
        (((1 : FractionalIdeal B⁰ L) : Submodule B L).restrictScalars A)) :
    ∃ x : L, Algebra.trace K L x = 1 ∧ x ∈ (1 : FractionalIdeal B⁰ L) := by
  obtain ⟨x, hx, hmem⟩ := IsDiscreteValuationRing.exists_trace_eq_one_mem_zpow_of_le_map_trace
    A K L B 0 (by rwa [zpow_zero])
  rw [neg_zero, zpow_zero] at hmem
  exact ⟨x, hx, hmem⟩

end TraceIdeal

section Different

variable (A K L B : Type*) [CommRing A] [CommRing B] [Field K] [Field L]
  [Algebra A B] [Algebra K L] [Algebra A K] [Algebra A L] [Algebra B L]
  [IsScalarTower A B L] [IsScalarTower A K L] [IsDomain A] [IsDomain B] [IsFractionRing A K]
  [IsFractionRing B L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [IsIntegralClosure B A L] [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
  [Module.IsTorsionFree A B]

example (m : ℕ) (hm : differentIdeal A B = maximalIdeal B ^ m) :
    ∃ x : L, Algebra.trace K L x = 1 ∧
      x ∈ ((Ideal.map (algebraMap A B) (maximalIdeal A) : Ideal B) : FractionalIdeal B⁰ L) ^
        (-⌊(m : ℚ) / ((maximalIdeal B).ramificationIdx A : ℚ)⌋) :=
  IsDiscreteValuationRing.exists_trace_eq_one_mem_zpow A K L B m hm

/-- An unramified-different case: if the different is trivial, some element of `B` has trace
one. -/
example (hm : differentIdeal A B = maximalIdeal B ^ 0) :
    ∃ x : L, Algebra.trace K L x = 1 ∧ x ∈ (1 : FractionalIdeal B⁰ L) := by
  obtain ⟨x, hx, hmem⟩ := IsDiscreteValuationRing.exists_trace_eq_one_mem_zpow A K L B 0 hm
  rw [Nat.cast_zero, zero_div, Int.floor_zero, neg_zero, zpow_zero] at hmem
  exact ⟨x, hx, hmem⟩

end Different
