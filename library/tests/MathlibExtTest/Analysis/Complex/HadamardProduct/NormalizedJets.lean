/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HadamardProduct.NormalizedJets

namespace MathlibExt.Analysis.Complex.HadamardProduct

local notation "J" => Complex.wimanTaylorCoefficient

example (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) : J (dslope f 0) 0 = J f 1 :=
  coeff_dslope hf 0

example (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    J (fun z => f z * f z) 1 = 2 * f 0 * J f 1 := by
  rw [coeff_mul hf hf]
  simp [Finset.sum_range_succ, coeff_zero]
  ring

end MathlibExt.Analysis.Complex.HadamardProduct
