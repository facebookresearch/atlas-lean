/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoCubicFamiliesOfKloostermanValuesAtSeven

import Mathlib

example : ∃ b : ZMod 7, b ≠ 0 ∧
    4 < (∑ j : Fin 6, let x := ((j.val + 1 : ℕ) : ZMod 7)
          ZMod.stdAddChar (x + b * x⁻¹)).re := by
  have h := MetaMathlibExt.two_cubic_families_of_kloosterman_values_at_seven.2.2.2.2.2
  simpa only [one_mul] using h
