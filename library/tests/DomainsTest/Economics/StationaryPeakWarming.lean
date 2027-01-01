/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.StationaryPeakWarming
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

open WantedExt.Economics.StationaryPeakWarmingWanted
open MathlibExt.Economics.CumulativeEmissionsWanted

-- A constant path satisfies the reduced equation at S = 2. Exercise the strict
-- comparative statics of the full theorem, not just the closed-form helper.
example (r : ℝ) (hr : 1 < r) :
    2 < stationaryWarming 1 0 2 0 1 1 1 (r * 1) 1 ∧
    stationaryWarming 1 0 2 0 1 (r * 1) 1 1 1 < 2 ∧
    stationaryWarming 1 0 2 0 1 1 (r * 1) 1 1 < 2 := by
  have h := cumulativeEmissions_stationaryPeakWarming 1 1 1 1 1 0 0 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) 0 0 0 2 (fun _ => 2) rfl rfl
    (hasDerivAt_const _ _) (by simp; exact hasDerivAt_const _ _)
    (by norm_num [effectiveDiscount]) (by norm_num)
  exact h.2.2.2.2.2.2.1 r hr (by norm_num)

-- A negative effective discount is possible even with positive ε, ζ, γ, φ, ϕ, η and ρ > n, since g
-- is unrestricted; here g = -2 and n = 0.
example (v : ℝ) (hv : 0 < v) : stationaryWarming 1 0 2 (-2) 1 2 3 3 v = -1 := by
  rw [stationaryWarming_eq _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv]
  norm_num [effectiveDiscount]

-- Zero effective discount gives no strict rise under a positive rescaling.
example (r : ℝ) : stationaryWarming 1 0 2 (-1) 1 1 1 r 1 = 0 := by
  norm_num [stationaryWarming, effectiveDiscount]

-- The adjustment rate 0.5 and discount gap 0.006 give a delay factor of 1.012.
example : ((0.006 : ℝ) + 0.5) / 0.5 = 1.012 := by norm_num
