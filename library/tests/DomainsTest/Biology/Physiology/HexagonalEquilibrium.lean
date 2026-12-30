/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.HexagonalEquilibrium

/-! # Stiffness at zero and on both sides of zero -/

open WantedExt.Biology.HexagonalSpringNetworkWanted Mesh

example : HasDerivAt (law true 0) 26 0 := by simpa [coeff] using law_deriv true 0 0

example : HasDerivAt (law true 0) 28 (-1) := by
  convert law_deriv true 0 (-1) using 1
  norm_num [coeff]

example : HasDerivAt (law false 0) 26 1 := by simpa [coeff] using law_deriv false 0 1

example (x : ℝ) : HasDerivAt (law true 6) 1 x := by
  convert law_deriv true 6 x using 1
  norm_num
