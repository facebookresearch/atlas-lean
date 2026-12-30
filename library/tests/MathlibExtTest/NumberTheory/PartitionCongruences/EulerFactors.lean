/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.EulerFactors

/-!
# The initial shift for the eta quotient at level 121
-/

open MathlibExt.PartitionCongruences MetaMathlibExt PowerSeries
open MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein

example : HasQSeries
    (X ^ 5 * (expand 121 (by decide) (pentagonalSeries ℂ) *
      PowerSeries.mk (fun n ↦ (partitionFunction n : ℂ))))
    (Eta.quotient 121) := by
  simpa only [pow_one] using
    quotient_expansion (N := 121) (r := 1) (h := 5) (by decide) (by decide)

example (n : ℕ) :
    coeff n (pentagonalSeries ℂ)⁻¹ = (partitionFunction n : ℂ) := by
  rw [partition_series, coeff_mk]
