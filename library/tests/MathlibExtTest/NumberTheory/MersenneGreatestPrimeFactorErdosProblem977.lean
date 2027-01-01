/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MersenneGreatestPrimeFactorErdosProblem977
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Eventual lower bounds on the greatest prime factor of Mersenne numbers -/

namespace MathlibExtTest.NumberTheory.MersenneGreatestPrimeFactorErdosProblem977

open Filter MathlibExt.NumberTheory.MersenneGreatestPrimeFactorErdosProblem977Wanted

example : ∀ᶠ n : ℕ in atTop, 100 * n < Nat.maxPrimeFac (2 ^ n - 1) := by
  have h := mersenneGreatestPrimeFactorOverN_holds
  unfold mersenneGreatestPrimeFactorOverN at h
  filter_upwards [h.eventually (eventually_gt_atTop 100), eventually_gt_atTop 0] with n hn hn₀
  exact_mod_cast (lt_div_iff₀ (by exact_mod_cast hn₀ : (0 : ℝ) < n)).mp hn

end MathlibExtTest.NumberTheory.MersenneGreatestPrimeFactorErdosProblem977
