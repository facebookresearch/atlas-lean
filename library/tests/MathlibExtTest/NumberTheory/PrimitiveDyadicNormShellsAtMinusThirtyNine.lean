/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitiveDyadicNormShellsAtMinusThirtyNine

open MetaMathlibExt

example : ∃ (k : ℕ) (z : QuadraticAlgebra ℤ (-10) 1), 0 < k ∧ 6 = 4*k+2 ∧
    (5:ℤ) = 2*z.re+z.im ∧ z.im = 1 := by
  obtain ⟨k,z,h,n,_,x,y⟩ :=
    (primitive_dyadic_norm_shells_in_the_two_orders_of_the_minus_thirty_nine_field
    6 (by decide) 5 1).2.mp (by decide)
  exact ⟨k,z,h,n,x,y.symm⟩
