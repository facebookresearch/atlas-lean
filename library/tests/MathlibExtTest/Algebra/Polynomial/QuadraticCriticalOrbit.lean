/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import MathlibExt.Algebra.Polynomial.QuadraticCriticalOrbit

open Polynomial

-- A nonmonic quadratic with a nonzero linear term: over 𝔽₃, 2X² + 2X fixes its critical point 1.
example : quadraticCriticalRepeatIndex (2 : ZMod 3) 2 0 (by decide) (by decide) = 2 := by
  refine (isLeast_quadraticCriticalRepeatIndex ..).unique
    ⟨⟨le_rfl, 1, le_rfl, by decide, ?_⟩, fun _ ht ↦ ht.1⟩
  have hγ : -(2 : ZMod 3) / (2 * 2) = 1 := (div_eq_iff (by decide)).2 (by decide)
  simp [quadraticCriticalImage, Function.iterate_succ_apply', hγ,
    show (2 : ZMod 3) + 2 = 1 from by decide]

-- For X² - 1 the orbit starts 0, -1, 0, -1. The return to 0 at index two does not count.
example : quadraticCriticalRepeatIndex (1 : ZMod 3) 0 (-1) (by decide) (by decide) = 3 := by
  refine (isLeast_quadraticCriticalRepeatIndex ..).unique
    ⟨⟨by decide, 1, le_rfl, by decide, ?_⟩, ?_⟩
  · simp [quadraticCriticalImage, Function.iterate_succ_apply']
  · rintro t ⟨ht, s, hs, hst, heq⟩
    by_contra h
    obtain rfl : t = 2 := by omega
    obtain rfl : s = 1 := by omega
    simp [quadraticCriticalImage, Function.iterate_succ_apply'] at heq
