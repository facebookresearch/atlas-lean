/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MultiSampleUrnComposition
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (k : ℕ) (hk : k ∈ Icc 1 3) : ((k:ℝ) * (4-k:ℕ)) ^ 2 ≤ 16 := by
  have h := multi_sample_urn_composition (I := Bool) 4 1 3 (by decide) (by decide)
    (fun _ => 1) (fun _ => 1) (by decide) (by decide)
  have m := (h.2.2.1 2 (by decide)).mpr (by constructor <;> intro <;> norm_num [Fintype.prod_bool])
  have cmp := m k hk
  norm_num [Fintype.prod_bool, pow_two] at cmp ⊢
  exact cmp
