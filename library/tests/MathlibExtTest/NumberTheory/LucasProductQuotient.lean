/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LucasProductQuotient

open MathlibExt.NumberTheory.SuperFibocatalanWanted

-- A repeated factor in the denominator cannot be canceled twice by one numerator factor.
example : ¬ ∃ q : MvPolynomial (Fin 2) ℤ, q * ([2, 2].map lucasPoly).prod =
    ([4].map lucasPoly).prod := by
  intro h
  have hcount := (lucasPoly_prod_quotient_iff [4] [2, 2] (by decide) (by decide)).1.mp h 2 (by decide)
  exact (by decide : ¬(2 ≤ 1)) hcount
