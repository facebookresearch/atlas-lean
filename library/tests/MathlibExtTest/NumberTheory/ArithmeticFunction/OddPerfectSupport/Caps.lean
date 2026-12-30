/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Caps

/-! # Gaps in lists of allowable primes -/

namespace MetaMathlibExt.OddPerfectSupport

example : gaps 5 0 5 [11, 31, 41, 61] = true := by decide +kernel
example : gaps 5 0 5 [11, 41] = false := by decide +kernel
example : gaps 1 11 5 [5, 7, 13] = true := by decide +kernel
example : ceilingProd [5, 7, 13] < 2 := by decide +kernel

end MetaMathlibExt.OddPerfectSupport
