/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BurnsPresentation.RankBounds
import MathlibExt.GroupTheory.BurnsPresentationInfiniteKourovka7Problem7

/-! # Tests for Burns's presentation and its Fibonacci cover -/

open MathlibExt.GroupTheory.BurnsPresentationInfiniteKourovka7Problem7Wanted

-- Check the result directly against the two relators, independently of the finiteness predicate.
example : Infinite (PresentedGroup ({FreeGroup.of 0 ^ 9,
    FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 1 ^ 2 * FreeGroup.of 0 ^ 2)⁻¹} :
      Set (FreeGroup (Fin 2)))) :=
  not_finite_iff_infinite.mp burnsGroupFinite_refuted

open BurnsPresentation

-- The commutator is a genuine involution, not the identity.
example : c ^ 2 = 1 ∧ c ≠ 1 := by
  refine ⟨by rw [sq, cc], fun h => ?_⟩
  have e := πc
  rw [h, map_one] at e
  exact (show (1 : Q) ≠ Z by decide) e

-- The first layer detects all quotient functions, and kernel differences kill them.
example (b : Q → K) (u : F) (hu : π u = 1) : Δ u (pull b) = 0 := by
  have h : pull b ∈ E 1 := by rw [← range_pull]; exact ⟨b, rfl⟩
  exact mem_E.mp h u hu

-- Two potentials integrating the same labeling differ by a constant.
example (f g : V) (h : grad (x, y) f = grad (x, y) g) (v : F) :
    f v - g v = f 1 - g 1 :=
  constant (f := f - g) (by rw [map_sub, h, sub_self]) v
