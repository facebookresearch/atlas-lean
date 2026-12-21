/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MeanBudgetRedundancySeparation

open InformationTheory

-- At 4 the unit mean budget allows mass exactly 1/4, not just a limiting supremum.
example := by
  have h := mean_budget_redundancy_separation.2.2.1 4
  norm_num at h
  exact h
