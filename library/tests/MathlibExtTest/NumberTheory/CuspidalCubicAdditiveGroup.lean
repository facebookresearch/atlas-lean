/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CuspidalCubicAdditiveGroup
import Mathlib.Algebra.Field.ZMod

open WeierstrassCurve.Affine

-- In characteristic two the tangent at (1,1) is vertical.
example (P : Point (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve (ZMod 2))) : P + P = 0 := by
  apply cuspidalCubicAddEquiv.injective
  simp [← two_nsmul, nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]
