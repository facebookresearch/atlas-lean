/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HadamardProduct.LinearVariation

namespace MathlibExt.Analysis.Complex.HadamardProduct

example (a : ℕ → ℂ) (ξ : ℂ) : direction a (kernelCoeffs ξ) 1 = ξ + a 1 := by
  simp [direction, kernelCoeffs, Finset.sum_range_succ]

example (a : ℕ → ℂ) (ξ : ℂ) :
    direction a (kernelCoeffs ξ) 2 = ξ ^ 2 + 2 * ξ * a 1 + 2 * a 2 := by
  simp [direction, kernelCoeffs, Finset.sum_range_succ]
  ring

end MathlibExt.Analysis.Complex.HadamardProduct
