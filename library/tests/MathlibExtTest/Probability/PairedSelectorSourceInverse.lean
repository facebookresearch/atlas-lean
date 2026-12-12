/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedSelectorSourceInverse
import Mathlib.Tactic

/-! # Source identification from pairwise winner observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1–6.1.2, finite sources and atom masses, pp. 169, 172–173; §6.2.1, independent copies, p. 180. Vadhan describes finite source laws and compares independent copies. The winner observation, inverse identity and stability estimate are proved here. -/

open MathlibExt.Probability.PairedSelectorSourceInverse
namespace PairedSelectorSourceInverseTest
-- In a fair pairwise comparison the output law equals the input law.
example (p : Bool → ℝ) (i : Bool) : p i * factor (fun _ _ ↦ 0) p i=p i := by simp [factor]
end PairedSelectorSourceInverseTest
