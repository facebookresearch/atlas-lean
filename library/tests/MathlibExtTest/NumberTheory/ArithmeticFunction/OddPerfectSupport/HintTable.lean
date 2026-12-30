/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.HintTable

/-! # Divisibility supplied by the table -/

namespace MetaMathlibExt.OddPerfectSupport

example : hints 5 4 = [11, 71] := by decide
example : hints 5 3 = [] := by decide
example : hints 101 1 = [] := by decide

example : Nat.Prime 305175781 ∧ 305175781 ∣ geom 5 12 := by
  obtain ⟨hp, _, _, hd⟩ := hints_spec (by decide : 305175781 ∈ hints 5 12)
  exact ⟨hp, hd⟩

end MetaMathlibExt.OddPerfectSupport
