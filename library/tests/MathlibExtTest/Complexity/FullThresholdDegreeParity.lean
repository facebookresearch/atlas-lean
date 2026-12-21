/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FullThresholdDegreeParity

open BooleanCube Finset
open scoped BigOperators

-- The full parity itself has no strict lower-degree separator.
example {n : ℕ} (hn : 0 < n) : ¬ ∃ p : BoolCube n → ℝ, MultilinearDegreeLE n p (n-1) ∧
    ∀ x, 0 < cubeChi n univ x * p x := by
  intro h
  exact ((lower_degree_threshold_iff_not_parity hn _ (cubeChi_eq_one_or_neg_one univ)).mp h).1 rfl
