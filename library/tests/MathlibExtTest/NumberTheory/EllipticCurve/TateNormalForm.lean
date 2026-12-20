/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EllipticCurve.TateNormalForm

open WeierstrassCurve

example : (tateNormalForm (4 : ℚ) 2).Δ = -1664 := by rw [tateNormalForm_Δ]; norm_num

example : ¬ (tateNormalForm (0 : ℚ) 2).IsElliptic := by
  rw [isElliptic_iff, tateNormalForm_Δ]; simp
