/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.KadiriPolynomialCheck

/-!
# Tests for the packed polynomial comparison
-/

open MetaMathlibExt.KadiriZeroFreeRegionRefined.Packed

example : check (X * Y + X * Y) ((X + Y) * (X + Y)) = true := by decide +kernel

-- A larger high coefficient cannot compensate for a smaller low one.
example : check (C 3 + X) (C 2 + X + Y) = false := by decide +kernel

-- The two encodings coincide, but the degree bound rules out the alias.
example : check ⟨X.code ^ 37, 1, 37⟩ Y = false := by decide +kernel

-- A digit using the guard bit exceeds the permitted mass.
example : check (C (2 ^ 1023)) (C (2 ^ 1023)) = false := by decide +kernel

example {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y + x * y ≤ (x + y) * (x + y) :=
  ((rep_X.mul rep_Y).add (rep_X.mul rep_Y)).le ((rep_X.add rep_Y).mul (rep_X.add rep_Y))
    hx hy (by decide +kernel)
