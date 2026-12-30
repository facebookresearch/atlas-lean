/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.QuadraticCharacter

open MetaMathlibExt.RegularOverpartitionDyadicDensity

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

example : squareSum (2 : ZMod 5) ^ 4 = 25 := by
  rw [squareSum_fourth (b := 2) (p := 5) (by decide) (by decide)]
  norm_num

example : squareSum (4 : ZMod 5) = squareSum (1 : ZMod 5) := by
  have hs : quadraticChar (ZMod 5) 4 = 1 := by
    rw [show (4 : ZMod 5) = 2 ^ 2 by decide]
    exact quadraticChar_sq_one' (by decide)
  simpa [hs] using squareSum_scale (p := 5) (h := 4) (b := 1) (by decide) (by decide) (by decide)

example : ∃ χ : DirichletCharacter ℤ 96, χ (-1) = 1 ∧ χ 5 = 1 := by
  obtain ⟨χ, he, hv⟩ := theta_character (α := 1) (N := 96) (by decide) (by decide)
  have hs : (3 * 2 ^ 1 : ZMod 5) = 1 := by decide
  exact ⟨χ, he, by simpa only [hs, map_one, Nat.cast_ofNat] using
    (hv 5 (by decide) (by decide))⟩
