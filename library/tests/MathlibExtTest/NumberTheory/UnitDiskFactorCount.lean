/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UnitDiskFactorCount
import Mathlib.Tactic

open Polynomial

-- Repeated factors contribute repeatedly, although the only distinct root here is one.
example : 3 ≤ outerRootCount ((X - C 1 : ℤ[X]) ^ 3) := by
  let g : ℤ[X] := X - C 1
  have hm : g.Monic := monic_X_sub_C _
  have hu : ¬IsUnit g := (irreducible_X_sub_C 1).not_isUnit
  have H := length_le_outerRootCount [g, g, g] (by simpa using hm.mul (hm.mul hm))
    (by simp [g, mul_coeff_zero]) (by simp [hu])
  simpa [g, pow_succ, mul_assoc] using H
