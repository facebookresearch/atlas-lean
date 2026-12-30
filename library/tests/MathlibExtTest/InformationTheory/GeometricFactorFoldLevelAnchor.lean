/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GeometricFactorFoldLevelAnchor
import Mathlib.Tactic

/-! # An absolute level breaks multiplicative fold ambiguities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2.4, Construction 5.23, p. 148. Vadhan groups polynomial evaluations at multiplicatively spaced keys. A ratio reader and a hidden geometric factor chain impose a different inverse problem here. -/

namespace GeometricFactorFoldLevelAnchorTest
open MathlibExt.InformationTheory.GeometricFactorFoldLevelAnchor

example : level 1 4 1 = 2 ∧ level 2 2 1 = 3 ∧
    level 1 4 (1/4)/level 1 4 1 = level 2 2 (1/2)/level 2 2 1 := by
  norm_num [level, Finset.prod_range_succ]

end GeometricFactorFoldLevelAnchorTest
