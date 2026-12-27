/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.GravityCurrentFront
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Checks for a gravity-current front

## i. Overview

For `g = 12` and densities `2` and `3`, the reduced gravity is `4`. A volume of `45`
over area `5` gives a thickness of `9`. With `Fr = 3/2` the speed is `9`.

## ii. Key results

Multiplying both densities by five preserves the speed. Quadrupling thickness or
doubling the Froude number separately doubles the speed in this example.

## iii. Table of contents

- A. Density ratio, thickness and Froude number

## iv. References

- `PhyslibExt.EarthScience.GravityCurrentFront`
-/

open EarthScience

/-! ## A. Density ratio, thickness and Froude number -/

example :
    gravityCurrentFrontSpeed 12 2 3 (45 / 5) (3 / 2) = 9 ∧
      gravityCurrentFrontSpeed 12 10 15 (45 / 5) (3 / 2) = 9 := by
  norm_num [gravityCurrentFrontSpeed]

example :
    gravityCurrentFrontSpeed 12 2 3 (180 / 5) (3 / 2) = 18 ∧
      gravityCurrentFrontSpeed 12 2 3 (45 / 5) 3 = 18 := by
  norm_num [gravityCurrentFrontSpeed]
