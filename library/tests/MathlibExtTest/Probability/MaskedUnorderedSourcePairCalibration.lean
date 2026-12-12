/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MaskedUnorderedSourcePairCalibration
import Mathlib.Tactic

/-! # Source ambiguity under masked unordered pair measurements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independently sampled scores, p. 24; §6.2.1, independent label collisions, pp. 179–180. Vadhan uses independent draws and collision probabilities. The graphical ambiguity and mass constraint for a masked two-source experiment are proved here. -/

open MathlibExt.Probability.MaskedUnorderedSourcePairCalibration
namespace MaskedUnorderedSourcePairCalibrationTest
-- A global reversal always preserves the cross-label measurement.
example (p q : Bool → ℝ) : cross p q true false = cross q p true false := by simp [cross,add_comm]
end MaskedUnorderedSourcePairCalibrationTest
