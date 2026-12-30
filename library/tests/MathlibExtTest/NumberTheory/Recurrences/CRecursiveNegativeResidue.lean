/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.CRecursiveNegativeResidue

/-! # Tests for iterated remainders with a negative residue -/

open MetaMathlibExt

-- Both reductions matter: the quotient 7 reduces to 2 and the remainder 9 to 4.
example : ((100 : ℤ) % 13) % 5 = 4 := by
  rw [emod_emod_eq_abs_mul_ediv_emod_of_neg (-2) 100 13 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide

-- At the smallest modulus, the quotient can reduce to zero even when 13 does not divide 30.
example : ((30 : ℤ) % 13) % 2 = 0 := by
  rw [emod_emod_eq_abs_mul_ediv_emod_of_neg (-1) 30 13 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide

-- With B = 10 ≡ -2 modulo 6, equality in the bound would give 6 instead of 0.
example : ((36 : ℤ) % 10) % 6 = 0 ∧ |(-2 : ℤ)| * (((36 : ℤ) / 10) % 6) = 6 := by decide
