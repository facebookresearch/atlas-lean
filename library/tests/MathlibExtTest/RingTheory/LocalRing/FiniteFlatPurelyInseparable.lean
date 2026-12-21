/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.LocalRing.FiniteFlatPurelyInseparable
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! Tests for `MathlibExt.RingTheory.LocalRing.FiniteFlatPurelyInseparable`. -/

open TensorProduct

namespace FiniteFlatPurelyInseparableTest

#check @isLocalRing_and_pow_sub_algebraMap_mem_nonunits

/-- Over a discrete valuation ring, the algebra is local. -/
example (R K A : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Flat R A]
    [IsLocalRing (K ⊗[R] A)] [IsPurelyInseparable K (IsLocalRing.ResidueField (K ⊗[R] A))] :
    IsLocalRing A :=
  (isLocalRing_and_pow_sub_algebraMap_mem_nonunits (R := R) (K := K) (A := A)).1

/-- In characteristic zero, the residue field of `A` is the residue field of `R`: every element
is congruent to an element of `R`. -/
example (R K A : Type) [CommRing R] [IsIntegrallyClosed R] [IsLocalRing R] [Field K] [CharZero K]
    [Algebra R K] [IsFractionRing R K] [CommRing A] [Algebra R A] [Module.Finite R A]
    [Module.Flat R A] [IsLocalRing (K ⊗[R] A)]
    [IsPurelyInseparable K (IsLocalRing.ResidueField (K ⊗[R] A))] (a : A) :
    ∃ r : R, a - algebraMap R A r ∈ nonunits A := by
  obtain ⟨n, r, h⟩ :=
    (isLocalRing_and_pow_sub_algebraMap_mem_nonunits (R := R) (K := K) (A := A)).2 a
  rw [ringExpChar.eq_one K, one_pow, pow_one] at h
  exact ⟨r, h⟩

end FiniteFlatPurelyInseparableTest
