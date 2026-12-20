/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepresentationBySquarePlusTwiceSquare

open MetaMathlibExt

-- 5 itself is excluded whereas 25 has the representation 5²+2·0².
example : ¬ ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = 5 := by
  intro h
  have he := (sq_add_two_mul_sq_rep_iff 5 (by decide)).mp h 5 (by decide) (Or.inl rfl)
  rw [(by decide : Nat.Prime 5).factorization_self] at he
  exact (by decide : ¬ Even 1) he
