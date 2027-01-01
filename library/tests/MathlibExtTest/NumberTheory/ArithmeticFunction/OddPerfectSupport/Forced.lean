/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Forced

/-! # The prime 31 forced by the square of five -/

namespace MetaMathlibExt.OddPerfectSupport

example : forced (root 2) = some 31 := by decide
example : needs false (root 2) = [31] := by decide
example : forced (addBase (root 2) 31) = none := by decide
example : needs false (addBase (root 2) 31) = [] := by decide
example : forced (root 0) = none := by decide

end MetaMathlibExt.OddPerfectSupport
