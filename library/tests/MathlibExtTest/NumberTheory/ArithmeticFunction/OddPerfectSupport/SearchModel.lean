/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.SearchModel

/-! # The large case, the last exact case, and the odd exponent -/

namespace MetaMathlibExt.OddPerfectSupport

example : 0 ∈ labels ∧ 38 ∈ labels ∧ 40 ∉ labels := by decide
example : bases (root 0) = [5, 7] := by decide
example : locked false (root 2) = false := by decide
example : locked false (⟨13, 1, true⟩ :: root 2) = true := by decide
example : locked true (root 0) = true := by decide
example : capacity true = 9 := rfl

end MetaMathlibExt.OddPerfectSupport
