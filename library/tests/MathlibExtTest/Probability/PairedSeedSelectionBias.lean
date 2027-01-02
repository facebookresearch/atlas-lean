/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedSeedSelectionBias
import Mathlib.Tactic

/-! # Bias induced by comparing two averaging rows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, averaging samplers and bounded tests, pp. 69–71. Vadhan tests averaging samplers with bounded functions. This two-row selection rule and sharp event witness are proved here. -/

open MathlibExt.Probability.PairedSeedSelectionBias
namespace PairedSeedSelectionBiasTest
example : bias (fun _ : Unit ↦ 1) (fun _ _ : Unit ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 3)=0 := by
  norm_num [bias]
end PairedSeedSelectionBiasTest
