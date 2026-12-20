/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.MetricDistortionBounds
import Mathlib.Tactic.NormNum

/-! # Size dependence of randomized metric distortion

Random dictatorship falls below $2.112$ at one size but exceeds it in the supremum over sizes.
-/

namespace CSLibExtTest.GameTheory.RandomizedDistortionLowerBound

open MathlibExt.GameTheory.SocialChoice.MetricDistortion (randomizedDistortion)
open MathlibExt.GameTheory.SocialChoice.MetricDistortionBounds

-- Two voters and three candidates rule out a lower bound at every fixed size.
example : randomizedDistortion (randomDictatorship (V := Fin 2) (C := Fin 3)) <
    ENNReal.ofReal 2.112 := by
  rw [(randomizedDistortion_randomDictatorship (V := Fin 2) (C := Fin 3)).1,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

-- The family includes three voters and four candidates.
example : ENNReal.ofReal 2.112 < ⨆ (n : ℕ) (m : ℕ),
    randomizedDistortion (randomDictatorship (V := Fin (n + 1)) (C := Fin (m + 1))) := by
  refine lt_of_lt_of_le ?_ (le_iSup_of_le 2 (le_iSup_of_le 3 le_rfl))
  rw [(randomizedDistortion_randomDictatorship (V := Fin 3) (C := Fin 4)).1,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)]
  norm_num

end CSLibExtTest.GameTheory.RandomizedDistortionLowerBound
