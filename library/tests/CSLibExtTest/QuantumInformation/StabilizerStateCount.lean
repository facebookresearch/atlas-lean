/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.QuantumInformation.StabilizerStateCount

/-! # Tests for the stabilizer state count -/

open WantedExt.QuantumInformation.StabilizerStateCountWanted

example : stabilizerStateCount 2 = 60 := by
  rw [stabilizerStateCount_eq.1]
  decide

example : Filter.Tendsto
    (fun n : ℕ => 2 * (Real.logb 2 (stabilizerStateCount n : ℝ) / (n : ℝ) ^ 2))
    Filter.atTop (nhds 1) := by
  simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using
    stabilizerStateCount_eq.2.const_mul 2
