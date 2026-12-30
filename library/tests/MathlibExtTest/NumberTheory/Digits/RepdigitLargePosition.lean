/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.RepdigitLargePosition

open MathlibExt.NumberTheory.NearRepdigit

-- The boundary m = 2n is included, even without any upper digit constraints.
example : Set.Finite {x : ℕ | ∃ n : ℕ, x ^ 3 < 10 ^ (2 * n) ∧
    (10 : ℤ) ^ n ∣ 9 * (x : ℤ) ^ 3 + 7} := by
  apply (finite_large_positions (l := 3) (c := 7) (by decide) (by decide)).subset
  rintro x ⟨n, hx, hd⟩
  exact ⟨2 * n, n, by omega, hx, hd⟩
