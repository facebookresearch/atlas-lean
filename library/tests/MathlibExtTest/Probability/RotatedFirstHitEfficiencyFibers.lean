/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RotatedFirstHitEfficiencyFibers
import Mathlib.Tactic

/-! # Rotated first-hit scans with private site efficiencies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent trials, pp. 24–25; §2.3.3, first witnesses, pp. 29–30. Vadhan uses independent trials and assigns an accepted input to its earliest witness. The cyclic first-hit recording experiment and its exact ambiguities are proved here. -/

namespace RotatedFirstHitEfficiencyFibersTest
open MathlibExt.Probability.RotatedFirstHitEfficiencyFibers
example : hit (fun _ : Fin 2 ↦ 1/2) (fun _ ↦ 1) 1 0=1/4 := by
  unfold hit
  rw [show (Finset.univ : Finset (Fin 2)).filter
    (fun j ↦ if (1:Fin 2) ≤ 0 then 1 ≤ j ∧ j < 0 else 1 ≤ j ∨ j < 0)={1} by decide]
  norm_num
end RotatedFirstHitEfficiencyFibersTest
