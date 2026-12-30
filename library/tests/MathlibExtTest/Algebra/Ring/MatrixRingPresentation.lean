/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Ring.MatrixRingPresentation

/-! # Tests for three-block reductions in the integer matrix ring presentation -/

open MatrixRingPresentation

private noncomputable abbrev gen (i : Fin 2) :=
  (relationIdeal 4).ringCon.mk' (FreeAlgebra.ι ℤ i)

local notation "x" => gen 0
local notation "y" => gen 1

-- The final exponent is retained even when it differs from both other exponents.
example : x * y ^ 2 * x ^ 3 = y * x ^ 3 ∧ y ^ 3 * x ^ 2 * y = y ^ 3 * x := by
  simpa [gen] using threeBlockWords (n := 4) (by decide) 1 2 3 (by decide)

example : x ^ 2 * y * x = x ^ 2 ∧ y * x * y ^ 2 = y ^ 2 := by
  simpa [gen] using threeBlockWords (n := 4) (by decide) 2 1 1 (by decide)

example : x * y * x = x ∧ y * x * y = y := by
  simpa [gen] using threeBlockWords (n := 4) (by decide) 1 1 1 (by decide)
