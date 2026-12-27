/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CorruptedContrastDiameter
import Mathlib.Tactic

/-! # Uncertainty of a signed contrast under faulty probes

Source: The signed contrast, metric constraint and two fault patterns are defined here, and the
bound is proved here. -/

namespace CorruptedContrastDiameterTest
open MathlibExt.Probability.CorruptedContrastDiameter

example : roof 10 (fun _ : Unit ↦ (3 : ℝ)) (fun _ ↦ 1) [()] 7 = 5 := by
  norm_num [roof, Real.dist_eq]

end CorruptedContrastDiameterTest
