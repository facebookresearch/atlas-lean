/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AnchorConditionedLeadingCoefficient
import Mathlib.Tactic

/-! # Conditional output support for exact-degree polynomial hashing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.5, polynomial evaluation families, pp. 72–73. Vadhan uses bounded-degree polynomial evaluations for independence. The exact-degree exclusion and transport after fixing anchors are proved here. -/

namespace AnchorConditionedLeadingCoefficientTest
open MathlibExt.Combinatorics.AnchorConditionedLeadingCoefficient
example : (extend ({1} : Finset ℚ) 3 2).eval 5 = 11 := by norm_num [extend]
end AnchorConditionedLeadingCoefficientTest
