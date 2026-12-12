/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExponentiallyTiltedEvaluationWords
import Mathlib.Tactic

/-! # Polynomial words with an exponential readout gain

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan evaluates message polynomials at named points. The joint gain and message recovery on an integer grid is derived here. -/

namespace ExponentiallyTiltedEvaluationWordsTest
open MathlibExt.InformationTheory.ExponentiallyTiltedEvaluationWords
example : word (Polynomial.X+1 : Polynomial ℚ) 2 3=32 := by norm_num [word]
end ExponentiallyTiltedEvaluationWordsTest
