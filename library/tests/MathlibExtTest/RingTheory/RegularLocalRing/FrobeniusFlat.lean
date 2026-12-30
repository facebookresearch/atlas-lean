/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.RegularLocalRing.FrobeniusFlat

/-!
# Tests: Frobenius on a regular local ring is flat
-/

open Polynomial

namespace MathlibExtTest.RingTheory.RegularLocalRing.FrobeniusFlat

/-- Frobenius on a regular local ring of prime characteristic `p` is flat. -/
example (A : Type*) [CommRing A] [IsRegularLocalRing A] (p : ℕ) [Fact p.Prime] [CharP A p] :
    (frobenius A p).Flat :=
  IsRegularLocalRing.flat_frobenius A p

/-- So are its iterates. -/
example (A : Type*) [CommRing A] [IsRegularLocalRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (n : ℕ) : (iterateFrobenius A p n).Flat :=
  IsRegularLocalRing.flat_iterateFrobenius A p n

/-- In characteristic zero the exponential characteristic is `1`. -/
example (A : Type*) [CommRing A] [IsRegularLocalRing A] [CharZero A] : (frobenius A 1).Flat :=
  IsRegularLocalRing.flat_frobenius A 1

/-- Frobenius on the local ring of the affine line at a prime ideal, over a field of prime
characteristic. -/
example (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (P : Ideal k[X]) [P.IsPrime] :
    have : CharP (Localization.AtPrime P) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 <| by
      rw [← map_natCast (algebraMap k[X] _), CharP.cast_eq_zero, map_zero]
    (frobenius (Localization.AtPrime P) p).Flat := by
  intro
  exact IsRegularLocalRing.flat_frobenius _ p

/-- A copy `B` of `A` on which `A` acts through Frobenius is a flat `A`-module. -/
example (A B : Type*) [CommRing A] [IsRegularLocalRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    [CommRing B] [Algebra A B] (e : A ≃+* B) (h : ∀ a, algebraMap A B a = e (a ^ p)) :
    Module.Flat A B := by
  have : algebraMap A B = (e : A →+* B).comp (frobenius A p) := RingHom.ext h
  rw [← RingHom.flat_algebraMap_iff, this]
  exact (IsRegularLocalRing.flat_frobenius A p).comp (.of_bijective e.bijective)

end MathlibExtTest.RingTheory.RegularLocalRing.FrobeniusFlat
