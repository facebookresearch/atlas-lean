/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UncalibratedSwitchVarianceWords
import Mathlib.Tactic

/-! # Polynomially changing selector reliability

We use real words and a probabilistic switch on the sampled keys, with a privately scaled
variance. Derived here. -/

namespace UncalibratedSwitchVarianceWordsTest
open MathlibExt.InformationTheory.UncalibratedSwitchVarianceWords

open Polynomial

example : (registers 0 X (C 0) 2).2.1 = 0 ∧
    (registers 0 X (C 0) 2).2.2 = C 2*X^2 := by simp [registers]

end UncalibratedSwitchVarianceWordsTest
