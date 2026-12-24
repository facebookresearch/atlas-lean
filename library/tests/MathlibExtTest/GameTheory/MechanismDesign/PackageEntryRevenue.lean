/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PackageEntryRevenue
import Mathlib.Tactic

open MathlibExt.GameTheory.PackageEntryRevenue

example : revenue 1 1 0 = 1 ∧ revenue 1 1 1 = 0 := by norm_num [revenue]
example : revenue 8 3 0 = 3 ∧ revenue 8 3 5 = 8 ∧ revenue 8 3 9 = 5 := by norm_num [revenue]
example : revenue 8 4 0 = revenue 8 4 9 := by norm_num [revenue]

open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction in
-- All three values one: the three VCG payments sum to zero.
example : ∑ i, vcgPayment (profile 1 1 1) i = 0 := by
  rw [revenue_eq_vcgPayment 1 1 1 (by norm_num) (by norm_num)]; norm_num [revenue]

