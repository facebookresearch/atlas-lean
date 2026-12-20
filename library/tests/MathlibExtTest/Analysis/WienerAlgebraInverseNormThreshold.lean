/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.WienerAlgebraInverseNormThreshold

/-!
# A consequence of the critical Wiener algebra threshold
-/

open MathlibExt.Analysis.WienerAlgebraInverseNormThresholdAMR22Problem5042Wanted

/-- A uniform bound at one quarter would put a member strictly below the infimum. -/
example : ¬ InverseBounded (1 / 4) := by
  intro h
  let A := {δ : ℝ | 0 < δ ∧ InverseBounded δ}
  have hA : BddBelow A := ⟨0, fun _ hx => hx.1.le⟩
  have hmem : (1 / 4 : ℝ) ∈ A := ⟨by norm_num, h⟩
  have hcrit : sInf A = 1 / 2 := criticalDeltaIsOneHalf_holds
  have hle := csInf_le hA hmem
  rw [hcrit] at hle
  norm_num at hle
