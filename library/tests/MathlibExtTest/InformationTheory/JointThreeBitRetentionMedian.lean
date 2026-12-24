/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.JointThreeBitRetentionMedian
import Mathlib.Tactic

/-! # Common retention for three bit outputs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan considers uniform laws on fixed supports. The minimum common deletion bill and all optimizing counts for three bit columns are proved here. -/

namespace JointThreeBitRetentionMedianTest
open MathlibExt.InformationTheory.JointThreeBitRetentionMedian

example : fair ![2,2,2,2] ∧ ¬ fair ![2,2,2,1] := by
  unfold fair
  decide

end JointThreeBitRetentionMedianTest
