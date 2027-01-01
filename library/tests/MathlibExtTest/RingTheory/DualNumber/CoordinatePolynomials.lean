/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Defs
import MathlibExt.RingTheory.DualNumber.CoordinatePolynomials
import MathlibExt.RingTheory.DualNumber.NilpotentAugmentation

/-! # Quotient coordinates and the two basis vectors of the square-zero extension -/

open Polynomial

namespace DualCoordinates

variable {R : Type*} [CommRing R]

-- Sending the class of T to the infinitesimal identifies the two coordinate vectors.
example : ∃ φ : D R →+* DualNumber R,
    φ.comp (inc R) = algebraMap R (DualNumber R) ∧
    φ 1 = DualNumber.basisAlong (Module.Basis.singleton Unit R) (Sum.inl ()) ∧
    φ (eps R) = DualNumber.basisAlong (Module.Basis.singleton Unit R) (Sum.inr ()) := by
  refine ⟨AdjoinRoot.lift (algebraMap R (DualNumber R)) DualNumber.eps
    (by rw [eval₂_X_pow, DualNumber.eps_pow_two]), ?_, ?_, ?_⟩
  · exact AdjoinRoot.lift_comp_of _
  · simp
  · simp [eps]

-- The class of T is a coefficient, while X is the outer indeterminate.
example (t : R[X] × R[X])
    (h : (X : Polynomial (D R)) + C (eps R) = t.1.map (inc R) + C (eps R) * t.2.map (inc R)) :
    t = (X, 1) := by
  exact (split _).2.2.unique h (by simp)

example (p : Polynomial (D (ZMod 1))) :
    ∃! t : (ZMod 1)[X] × (ZMod 1)[X],
      p = t.1.map (inc (ZMod 1)) + C (eps (ZMod 1)) * t.2.map (inc (ZMod 1)) :=
  (split p).2.2

end DualCoordinates
