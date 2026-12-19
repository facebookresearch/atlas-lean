/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.CoordinateMultiplierRange

/-!
# Endpoint tests for the range of the shifted coordinate multiplier
-/

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.FunctionalAnalysis.LpMultiplicationOperator

local notation "μ" => volume.restrict (Icc (0 : ℝ) 1)

-- At zero the shift disappears, even for a purely imaginary constant.
example (h : MemLp Complex.ofReal ∞ μ) :
    Lp.const 2 μ Complex.I ∉ Set.range (lpMulCLM Complex.ofReal h) := by
  simpa using
    const_notMem_range_lpMulCLM_sub_algebraMap (t := 0) ⟨le_rfl, zero_le_one⟩ Complex.I_ne_zero

-- At one the shift is the identity operator.
example (h : MemLp Complex.ofReal ∞ μ) :
    Lp.const 2 μ (1 : ℂ) ∉ Set.range
      (lpMulCLM Complex.ofReal h - (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) := by
  simpa using
    const_notMem_range_lpMulCLM_sub_algebraMap (t := 1) ⟨zero_le_one, le_rfl⟩ one_ne_zero
