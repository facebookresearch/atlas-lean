/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CommensurateShiftRatioWords
import Mathlib.Tactic

/-! # Commensurate strides of polynomial ratio words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan represents messages by evaluations. The ratio comparison and its multiplicative stride ambiguity are derived here. -/

namespace CommensurateShiftRatioWordsTest
open MathlibExt.InformationTheory.CommensurateShiftRatioWords

example : (block Polynomial.X 1 3).eval 2 = 24 := by
  norm_num [block,Polynomial.eval_comp]

end CommensurateShiftRatioWordsTest
