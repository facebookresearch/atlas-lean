/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceSpacing

/-!
# The diagonal of the geometric kernel
-/

open MathlibExt.Combinatorics.PrimeWalk Finset

example (s : ℝ) (m : ℕ) : pairSum s {m} 1 1 = rho s m := by
  simp [pairSum, abs_of_nonneg (rho_nonneg ..)]

example : (2 : ℝ) ^ 250 ≤ (splitAtScale 2 : ℝ) := (split_bounds le_rfl).1
