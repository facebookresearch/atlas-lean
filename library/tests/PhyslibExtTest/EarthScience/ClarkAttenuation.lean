/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.ClarkAttenuation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Checks for the Clark routing step

## i. Water balance and limiting cases
-/

open EarthScience
open scoped NNReal

-- The change in storage equals net inflow integrated over the step.
example (dt : {t : ℝ // 0 < t}) (R I : ℝ≥0) (O₀ : ℝ) :
    let out := clarkAttenuationStep dt R I O₀
    (R : ℝ) * (out.1 - O₀) = dt.val * ((I : ℝ) - out.2) := by
  have hdt : 0 < dt.val := dt.property
  dsimp [clarkAttenuationStep]
  field_simp [hdt]
  ring

-- Zero storage permits a negative end value even though the mean equals the inflow.
example : clarkAttenuationStep ⟨1, by norm_num⟩ 0 1 3 = (-1, 1) := by
  norm_num [clarkAttenuationStep]

-- Start from rest and pass the endpoint to the next step.
example :
    let dt : {t : ℝ // 0 < t} := ⟨2, by norm_num⟩
    let first := clarkAttenuationStep dt 3 8 0
    first.2 = 2 ∧ clarkAttenuationStep dt 3 0 first.1 = (2, 3) := by
  norm_num [clarkAttenuationStep]
