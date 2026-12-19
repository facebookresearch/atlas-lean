/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.IndustrialOrganization.CaptiveCustomerPricing
import Mathlib.Tactic

open MathlibExt.GameTheory.CaptiveCustomerPricing MeasureTheory

-- Equal quotes have different revenues, unlike the continuous equilibrium draws.
example : revenue true (quote 0) (quote 0) = 1 ∧ revenue false (quote 0) (quote 0) = 1/2 := by
  norm_num [revenue, quote]

-- Pricing at zero sacrifices the entire captive revenue, whereas a supported quote earns one.
example : (∫ u : unitInterval, revenue false 0 (quote u)) = 0 ∧
    (∫ u : unitInterval, revenue true (quote 1) (quote u)) = 1 := by
  constructor
  · simp [revenue]
  · rw [expected_revenue]; norm_num [quote]
