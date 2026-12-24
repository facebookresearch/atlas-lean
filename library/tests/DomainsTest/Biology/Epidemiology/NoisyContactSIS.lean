/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.NoisyContactSISOU
import Mathlib.Tactic.NormNum

/-! Checks of the odds substitution, the OU quadratic, and the white-noise conventions. -/

namespace DomainsTest.Biology.Epidemiology.NoisyContactSIS

open Domains.Biology.Epidemiology.NoisyContactSIS

example : inverseOdds 1 = 1 / 2 := by norm_num [inverseOdds]

example : HasDerivAt inverseOdds (1 / 4) 1 := by
  have h := (inverseOdds_properties (show (0 : ℝ) < 1 by norm_num)).2.2
  norm_num at h ⊢
  exact h

example : (ouCoefficients 2 1 1).absDiscriminant = 3 / 4 := by
  rw [ou_absDiscriminant_eq]
  norm_num [ouCoefficients]

example : ouClosure 2 0 (1 / 3) = 1 / 2 := ouClosure_at_zero_correlation _ _

example : whiteSlope .stratonovich (4 / 3) 16 (1 / 2) < 0 ∧
    0 < whiteSlope .stratonovich (4 / 3) 16 (3 / 4) :=
  ⟨stratonovich_largeNoise_slopes.1, stratonovich_largeNoise_slopes.2.1⟩

end DomainsTest.Biology.Epidemiology.NoisyContactSIS
