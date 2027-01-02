/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.ElevenSeries

/-!
# The normalized quotient at infinity
-/

open MathlibExt.PartitionCongruences.Eleven PowerSeries

example : constantCoeff (H * G⁻¹) = 5 := by
  simp [input_leads.1, input_leads.2.1]

example : constantCoeff (expand 11 (by decide) E * (G⁻¹) ^ 2) = 1 := by
  simp [input_leads.1, input_leads.2.2]
