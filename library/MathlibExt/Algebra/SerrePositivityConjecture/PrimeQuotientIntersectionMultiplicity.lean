/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.RegularLocalRing.Defs

open scoped BigOperators

namespace OpenProblem1469

universe u

/-- An ideal in a commutative local semiring (for example a commutative local ring) is
maximal-primary when it is primary and its radical is the maximal ideal. -/
def IsMaximalPrimary (R : Type u) [CommSemiring R] [IsLocalRing R]
    (I : Ideal R) : Prop :=
  I.IsPrimary ∧ I.radical = IsLocalRing.maximalIdeal R

/-- The `i`-th Tor module `Tor_i^R(R ⧸ P, R ⧸ Q)`, as a type. -/
noncomputable abbrev torOfQuotients (R : Type u) [CommRing R]
    (P Q : Ideal R) (i : ℕ) : Type u :=
  (((CategoryTheory.Tor (ModuleCat.{u} R) i).obj
    (ModuleCat.of R (R ⧸ P))).obj (ModuleCat.of R (R ⧸ Q)))

/-- `HasIntersectionMultiplicity R P Q χ` says that all the Tor lengths are
finite, vanish in sufficiently high degrees, and have alternating sum `χ`. -/
def HasIntersectionMultiplicity (R : Type u) [CommRing R]
    (P Q : Ideal R) (χ : ℤ) : Prop :=
  ∃ lengths : ℕ → ℕ,
    (∀ i, Module.length R (torOfQuotients R P Q i) = (lengths i : ℕ∞)) ∧
      Set.Finite (Function.support lengths) ∧
      χ = ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (lengths i : ℤ)

/-- Serre's positivity conjecture for proper intersections of prime quotients in
a regular local ring. -/
def statement : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (P Q : Ideal R),
      P.IsPrime →
      Q.IsPrime →
      Module.length R (R ⧸ (P ⊔ Q)) < ⊤ →
      ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) = ringKrullDim R →
      ∃ χ : ℤ, HasIntersectionMultiplicity R P Q χ ∧ 0 < χ

end OpenProblem1469
