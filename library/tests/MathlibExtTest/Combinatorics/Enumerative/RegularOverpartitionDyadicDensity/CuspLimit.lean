/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.CuspLimit

open MetaMathlibExt.RegularOverpartitionDyadicDensity Complex

example : thetaFactor I (2 * I) ^ 2 = (1 / 2 : ℂ) := by
  rw [thetaFactor_sq]
  field_simp

example : squareSum (0 : ZMod 1) = 1 := by
  simp [squareSum]

example (z : ℂ) (hz : 0 < z.im) :
    jacobiTheta (2 * 1 * z) = thetaFactor z z * squareSum (0 : ZMod 1) *
      jacobiTheta (2 * 1 * z) := by
  simpa using theta_at_cusp (p := 1) hz hz 0 0 (Subsingleton.elim ..)
    (by simp) (by simp) 1 (by decide) (dvd_zero _)
