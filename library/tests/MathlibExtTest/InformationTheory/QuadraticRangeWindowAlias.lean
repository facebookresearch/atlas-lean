/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.QuadraticRangeWindowAlias
import Mathlib.Tactic

/-! # Range-only readings of windowed quadratic symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan represents words by polynomial evaluations over finite fields. The real convex quadratic range meter, its two-dose comparison and resolution boundary are derived here. -/

namespace QuadraticRangeWindowAliasTest
open MathlibExt.InformationTheory.QuadraticRangeWindowAlias

example : reading 2 0 1 0=6 := by norm_num [reading]

end QuadraticRangeWindowAliasTest
