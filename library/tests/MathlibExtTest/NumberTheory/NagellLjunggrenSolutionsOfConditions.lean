/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NagellLjunggrenSolutionsOfConditions

open MetaMathlibExt

-- Each of the four alternatives occurs, including the negative base.
example : (3 : ℤ) ^ 5 - 1 = (3 - 1) * 11 ^ 2 ∧ (7 : ℤ) ^ 4 - 1 = (7 - 1) * 20 ^ 2 ∧
    (18 : ℤ) ^ 3 - 1 = (18 - 1) * 7 ^ 3 ∧ (-19 : ℤ) ^ 3 - 1 = (-19 - 1) * 7 ^ 3 := by
  decide

-- For negative bases the least permitted length is the only possibility.
example (x y : ℤ) (n : ℕ) (hx : x ≤ -2) (hy : 1 < y) (hn : 2 < n) (h3 : 3 ∣ n)
    (h : x ^ n - 1 = (x - 1) * y ^ 3) : x = -19 ∧ y = 7 ∧ n = 3 := by
  have he := nagell_ljunggren_solutions_of_conditions x y n 3 (by omega) hy hn (by decide) h
    (Or.inr (Or.inl h3))
  simp only [Prod.mk.injEq] at he
  omega

-- A length one modulo six need not be a multiple of three or four.
example (x y : ℤ) (hx : 1 < x.natAbs) (hy : 1 < y) :
    x ^ 7 - 1 ≠ (x - 1) * y ^ 3 := by
  intro h
  have he := nagell_ljunggren_solutions_of_conditions x y 7 3 hx hy (by decide) (by decide) h
    (by decide)
  simp only [Prod.mk.injEq] at he
  omega

-- A composite exponent cannot give a further perfect power at length four.
example (x y : ℤ) (hx : 1 < x.natAbs) (hy : 1 < y) :
    x ^ 4 - 1 ≠ (x - 1) * y ^ 6 := by
  intro h
  have he := nagell_ljunggren_solutions_of_conditions x y 4 6 hx hy (by decide) (by decide) h
    (by decide)
  simp only [Prod.mk.injEq] at he
  omega
