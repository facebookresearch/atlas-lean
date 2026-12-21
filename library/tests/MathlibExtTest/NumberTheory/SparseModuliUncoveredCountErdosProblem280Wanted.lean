/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SparseModuliUncoveredCountErdosProblem280Wanted

namespace MathlibExt.NumberTheory.SparseModuliUncoveredCountErdosProblem280Wanted

/-- The statement is proved and available under its name. -/
example : ¬ uncoveredCountNotLittleO := uncoveredCountNotLittleO_refuted

/-- With `n k = 2 ^ k` and `a k = 2 ^ (k - 1) + 1`, exactly one `m < 2 ^ k` is uncovered, for
`k = 4`. -/
example : uncoveredBelow (fun i => 2 ^ i) (fun i => 2 ^ (i - 1) + 1) 4 = 1 :=
  uncoveredBelow_two_pow 4 (by norm_num)

/-- The growth condition of the statement holds for `n k = 2 ^ k` at `k = 5`, `ε = 1 / 4`. -/
example : (1 + (1 / 4 : ℝ)) * (5 : ℕ) * Real.log (5 : ℕ) < ((2 ^ 5 : ℕ) : ℝ) :=
  growth_two_pow 5 (by norm_num)

/-- `m = 1` is in none of the classes. -/
example (i : ℕ) (hi : 1 ≤ i) : ¬ (1 : ℤ) ≡ 2 ^ (i - 1) + 1 [ZMOD ((2 ^ i : ℕ) : ℤ)] :=
  not_modEq_one i hi

end MathlibExt.NumberTheory.SparseModuliUncoveredCountErdosProblem280Wanted
