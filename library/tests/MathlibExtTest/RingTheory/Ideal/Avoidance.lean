/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Avoidance
import Mathlib.RingTheory.Ideal.Operations

/-!
# Tests for avoidance of a family of ideals

The empty family and every one-member family satisfy avoidance, and so does every finite set of
prime ideals, by prime avoidance.
-/

namespace MathlibExtTest.RingTheory.Ideal.Avoidance

variable {R : Type*} [CommRing R]

/-- The empty family satisfies avoidance: every ideal contains `0`, which lies in no member. -/
example : Ideal.SatisfiesAvoidance (∅ : Set (Ideal R)) := fun J hJ => by
  simpa using hJ J.zero_mem

/-- A family with one member satisfies avoidance. -/
example (I : Ideal R) : Ideal.SatisfiesAvoidance ({I} : Set (Ideal R)) := fun J hJ =>
  ⟨I, rfl, fun x hx => by simpa using hJ hx⟩

/-- A finite set of prime ideals satisfies avoidance, by prime avoidance. -/
example (s : Finset (Ideal R)) (hs : ∀ P ∈ s, P.IsPrime) :
    Ideal.SatisfiesAvoidance (s : Set (Ideal R)) := fun _ hJ =>
  (Ideal.subset_union_prime (f := id) ⊥ ⊥ fun P hP _ _ => hs P hP).mp hJ

end MathlibExtTest.RingTheory.Ideal.Avoidance
