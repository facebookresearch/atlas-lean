/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CappedExposureSaddleLoadInverse
import Mathlib.Tactic

/-! # Inferring oracle loads from an interior balanced design

The hidden loads here enter an inverse-effort second moment against an adversary with capped
fractional exposure. -/

namespace CappedExposureSaddleLoadInverseTest
open MathlibExt.Probability.CappedExposureSaddleLoadInverse

example : demand (fun _ : Unit ↦ 1) 2 = 1/2 ∧ demand (fun _ : Unit ↦ 1) (1/2) = 1 := by
  norm_num [demand]

end CappedExposureSaddleLoadInverseTest
