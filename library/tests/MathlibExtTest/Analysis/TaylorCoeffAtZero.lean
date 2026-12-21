/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.TaylorCoeffAtZero

/-! Tests for `taylorCoeff`: the zeroth coefficient is the value at `0`, and every coefficient of
the zero function vanishes. -/

namespace MathlibExtTest.Analysis.TaylorCoeffAtZero

open MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted

example (f : ℂ → ℂ) : taylorCoeff f 0 = f 0 := by
  simp [taylorCoeff]

example (n : ℕ) : taylorCoeff (fun _ => (0 : ℂ)) n = 0 := by
  simp [taylorCoeff]

end MathlibExtTest.Analysis.TaylorCoeffAtZero
