/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiveAdicTwoEquationNewtonExample

open MetaMathlibExt PadicInt

example [Fact (Nat.Prime 5)] :
    ∃ x y : ℤ_[5], x ^ 3 + x * y + 6 * y ^ 3 = 1 ∧ x ^ 2 * y + x * y ^ 2 + 5 * y = 0 ∧
    toZMod x = 0 ∧ toZMod y = 1 := by
  obtain ⟨⟨x,y⟩,⟨F,G,X,Y⟩,_⟩ := five_adic_two_equation_newton_example.1
  exact ⟨x,y,sub_eq_zero.mp F,G,X,Y⟩
