/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuinticTenFourthPowerSymmetricGalois

open Polynomial MetaMathlibExt

example (z : ℂ) (h : aeval z (X ^ 5 - C 10 * X ^ 4 + C 2 : ℚ[X]) = 0) :
    z ∉ solvableByRad ℚ ℂ :=
  quintic_ten_fourth_power_symmetric_galois.2.2.2.2 z h
