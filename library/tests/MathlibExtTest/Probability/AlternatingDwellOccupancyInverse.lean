/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AlternatingDwellOccupancyInverse
import Mathlib.Tactic

/-! # Alternating holding-time laws from paired occupancy observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walks and hitting times, pp. 35–37. Vadhan discusses walks and hitting times. The alternating renewal readout and its finite-prefix inverse are proved here. -/

open MathlibExt.Probability.AlternatingDwellOccupancyInverse
namespace AlternatingDwellOccupancyInverseTest
-- If both starts stay put through the first tick, neither duration law has a one-tick atom.
example : recover (fun _ ↦ 1) (fun _ ↦ 1) 0=0 := by
  let u := fun _ : ℕ ↦ (1:ℝ); let z := fun _ : ℕ ↦ (0:ℝ)
  have same := (prefixLaw 1 u u).1 z z
  have fit := same.mp (by simp [u,z])
  exact (fit.2.2.1 0 (by decide)).symm
end AlternatingDwellOccupancyInverseTest
