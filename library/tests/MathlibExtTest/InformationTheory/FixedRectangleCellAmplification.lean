/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedRectangleCellAmplification
import Mathlib.Tactic

/-! # Cell recovery from flat rectangle tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan considers uniform distributions on finite supports. The centered rectangle-to-cell inverse modulus and its extremizer are derived here. -/

namespace FixedRectangleCellAmplificationTest
local notation "mass" => MathlibExt.Probability.FlatRectangleEntryInversion.rectangle

example : mass (fun a b : Bool ↦ if a=b then (1:ℝ) else -1) {true} {false}= -1 := by
  simp [MathlibExt.Probability.FlatRectangleEntryInversion.rectangle]

end FixedRectangleCellAmplificationTest
