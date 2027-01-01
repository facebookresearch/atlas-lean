/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.PartialProducts

/-! # Initial ratios and loose versus insufficient upper bounds -/

namespace MetaMathlibExt.OddPerfectSupport

example : (interval false (root 2)).u = 31 * 7 := by decide
example : (interval false (root 2)).b = 50 * 6 := by decide
example : (interval true (root 0)).d = 2 * 7 ^ 4 * 5 ^ 40 := by decide
example : viable (interval false (root 2)) 11 8 = true := by decide
example : viable (interval false (root 2)) 101 8 = false := by decide

end MetaMathlibExt.OddPerfectSupport
