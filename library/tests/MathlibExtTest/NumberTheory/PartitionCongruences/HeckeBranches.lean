/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.HeckeBranches

/-!
# The action on a single Fourier term
-/

open MathlibExt.PartitionCongruences PowerSeries ModularForm
open MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein

example : HasQSeries X (ModularForm.heckeU 0 7 (seriesParam ^ 7)) := by
  have h := average_series (p := 7) (by decide) (HasQSeries.variable_series.pow 7)
  have e : PowerSeries.heckeU 7 (X ^ 7) = (X : ℂ⟦X⟧) := by
    ext1 n
    simp [coeff_X_pow, coeff_X]
  rwa [e] at h
