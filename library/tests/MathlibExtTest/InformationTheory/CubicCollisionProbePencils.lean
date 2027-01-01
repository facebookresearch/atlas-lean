/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CubicCollisionProbePencils
import Mathlib.Tactic

/-! # Two-collision pencils for cubic evaluation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan evaluates polynomial messages in a field. The anonymous within-pair collision experiment and its precise ambiguity are derived here. -/

namespace CubicCollisionProbePencilsTest
open MathlibExt.InformationTheory.CubicCollisionProbePencils
example : value (1:ℚ) 0 (-1) 2 (-1)=value 1 0 (-1) 2 0 ∧
    value (1:ℚ) 0 (-1) 2 0=value 1 0 (-1) 2 1 := by norm_num [value]
end CubicCollisionProbePencilsTest
