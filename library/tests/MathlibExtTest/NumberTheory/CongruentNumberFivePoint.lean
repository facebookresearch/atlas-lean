/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CongruentNumberFivePoint

open WeierstrassCurve.Affine

example : congruentNumberFivePoint.xRep 0 = -4 := rfl

-- No positive multiple of the designated rational point is the point at infinity.
example (n : ℕ) (hn : 0 < n) : n • congruentNumberFivePoint ≠ 0 := fun h ↦
  not_isOfFinAddOrder_congruentNumberFivePoint (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, h⟩)
