/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LatticeExteriorBoundary
import Mathlib.Data.Fintype.BigOperators

/-!
# Tests for the exterior boundary of a finite subset of `ℤ^d`

* the empty set has empty exterior boundary;
* the exterior boundary of a single point is its unit cube without the point, `3^d - 1` points,
  so `8` points in the plane;
* in the plane, the point `(2, -1)` is in the exterior boundary of `{(1, 0)}`, at sup distance
  `1`, while `(3, 0)` is not.
-/

namespace MathlibExtTest.Combinatorics.LatticeExteriorBoundary

open MathlibExt.Combinatorics.LatticeExteriorBoundary

/-- The empty set has empty exterior boundary. -/
example (d : ℕ) : exteriorBoundary (∅ : Finset (Fin d → ℤ)) = ∅ := by
  simp [exteriorBoundary]

/-- A single point has `3^d - 1` exterior boundary points. -/
theorem card_exteriorBoundary_singleton (d : ℕ) (j : Fin d → ℤ) :
    (exteriorBoundary {j}).card = 3 ^ d - 1 := by
  have h3 : ∀ k, (Finset.Icc (j k - 1) (j k + 1)).card = 3 := fun k => by
    rw [Int.card_Icc]
    omega
  rw [exteriorBoundary, Finset.singleton_biUnion, Finset.card_sdiff_of_subset (by simp)]
  simp [h3]

/-- In the plane, a single point has `8` exterior boundary points. -/
example : (exteriorBoundary ({0} : Finset (Fin 2 → ℤ))).card = 8 :=
  card_exteriorBoundary_singleton 2 0

/-- `(2, -1)` is at sup distance `1` from `(1, 0)`, so it is in the exterior boundary. -/
example : (![2, -1] : Fin 2 → ℤ) ∈ exteriorBoundary {![1, 0]} := by
  rw [mem_exteriorBoundary]
  exact ⟨by decide, ![1, 0], Finset.mem_singleton_self _, by decide⟩

/-- `(3, 0)` is at sup distance `2` from `(1, 0)`, so it is not. -/
example : (![3, 0] : Fin 2 → ℤ) ∉ exteriorBoundary {![1, 0]} := by
  rw [mem_exteriorBoundary]
  rintro ⟨-, j, hj, h⟩
  rw [Finset.mem_singleton] at hj
  subst hj
  have := h 0
  simp at this

end MathlibExtTest.Combinatorics.LatticeExteriorBoundary
