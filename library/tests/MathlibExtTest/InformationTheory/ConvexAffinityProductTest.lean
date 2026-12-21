/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ConvexAffinityProductTest

open InformationTheory Finset Set Real

-- Singleton fair-coin families meet the strict positivity and compactness hypotheses.
example := by
  let r := fun _ : Bool => (1/2:ℝ)
  have law : ∀ z ∈ ({r}:Set (Bool → ℝ)), (∀ x, 0 < z x) ∧ (∑ x, z x) = 1 := by
    intro z hz; obtain rfl := Set.mem_singleton_iff.mp hz
    constructor <;> norm_num [r]
  exact convex_affinity_product_test {r} {r} (singleton_nonempty _) (singleton_nonempty _)
    isCompact_singleton isCompact_singleton (convex_singleton _) (convex_singleton _) law law
