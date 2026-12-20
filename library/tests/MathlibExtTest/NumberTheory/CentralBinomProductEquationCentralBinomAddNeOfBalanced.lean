/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfBalanced

/-!
# Tests for central binomial products in the balanced range
-/

namespace MathlibExtTest.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfBalanced

open MetaMathlibExt

-- Shift below `a` (`x = 2 < a = 60`), with `k = 100` well inside the balanced range.
example : (60 + 40 : ℕ).centralBinom ≠ (60 : ℕ).centralBinom * (2 + 2 * 40 : ℕ).choose 40 :=
  centralBinom_add_ne_of_balanced 2 60 40 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

-- Shift at least `a` (`x = 100 ≥ a = 40`), where Allen's inequality is strict.
example : (40 + 60 : ℕ).centralBinom ≠ (40 : ℕ).centralBinom * (100 + 2 * 60 : ℕ).choose 60 :=
  centralBinom_add_ne_of_balanced 100 40 60 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

-- A large index sum, beyond the range covered by the finite check in Proposition 4.
example : (700000 + 300000 : ℕ).centralBinom ≠
    (700000 : ℕ).centralBinom * (5 + 2 * 300000 : ℕ).choose 300000 :=
  centralBinom_add_ne_of_balanced 5 700000 300000 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- For `k = 90` and `a = b = 45`, no shift `x ≥ 2` solves the equation. -/
example (x : ℕ) (hx : 2 ≤ x) :
    (45 + 45 : ℕ).centralBinom ≠ (45 : ℕ).centralBinom * (x + 2 * 45).choose 45 :=
  centralBinom_add_ne_of_balanced x 45 45 hx (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- For a balanced split of a large `k`, every shift `x ≥ 2` fails. -/
example (a b x : ℕ) (hx : 2 ≤ x) (hk : a + b = 1000) (ha : 200 ≤ a) (ha' : a ≤ 900) :
    (1000 : ℕ).centralBinom ≠ a.centralBinom * (x + 2 * b).choose b := by
  have h := centralBinom_add_ne_of_balanced x a b hx (by omega) (by omega) (by omega)
    (by omega) (by omega)
  rwa [hk] at h

end MathlibExtTest.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfBalanced
