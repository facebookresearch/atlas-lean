/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityDensity

/-! # Tests of indecomposable density at the smallest base and at an odd base -/

open MetaMathlibExt Filter Topology

-- In base two, the result does not require a nonzero constant coefficient.
private theorem binary_density : Tendsto (fun n : ℕ =>
    ({a : Fin (n + 1) → Fin 2 | digitSeq a n ≠ 0 ∧ IsMaxMinIndecomposable (digitSeq a)}.ncard
        : ℝ) / ({a : Fin (n + 1) → Fin 2 | digitSeq a n ≠ 0}.ncard : ℝ)) atTop (𝓝 1) :=
  maxMin_indecomposable_density le_rfl

-- In base five the middle level differs from the support of nonzero digits.
private theorem eventually_base_five : ∀ᶠ n : ℕ in atTop, ∃ a : Fin (n + 1) → Fin 5,
    digitSeq a n ≠ 0 ∧ IsMaxMinIndecomposable (digitSeq a) := by
  have ht := maxMin_indecomposable_density (by decide : 2 ≤ 5)
  filter_upwards [ht.eventually (lt_mem_nhds zero_lt_one)] with n hn
  by_contra h
  have he : {a : Fin (n + 1) → Fin 5 | digitSeq a n ≠ 0 ∧
      IsMaxMinIndecomposable (digitSeq a)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun a ha => h ⟨a, ha⟩
  simp [he] at hn
