/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RunRotationPriceFibers
import Mathlib.Tactic

/-! # Rotation bills for binary runs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan measures disagreement at individual coordinates. The priced substring rotations and their complete ambiguity are derived here. -/

namespace RunRotationPriceFibersTest
open MathlibExt.InformationTheory.RunRotationPriceFibers

example : bill (fun _ ↦ 1) (fun i z ↦ (i:ℤ)+z) 0 2 0 = 6 := by decide

end RunRotationPriceFibersTest
