/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HighlyCompositeCount

open MathlibExt.NumberTheory.HighlyCompositeCountErdosProblem381Wanted

-- The count starts at one, and the right endpoint is included.
example {x : ℝ} (hx : x < 1) : highlyCompositeCount x = 0 := by
  have h : {n : ℕ | n.IsHighlyComposite ∧ (n : ℝ) ≤ x} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro n ⟨hn, hnx⟩
    exact hx.not_ge ((show (1 : ℝ) ≤ n by exact_mod_cast hn.1).trans hnx)
  rw [highlyCompositeCount, h, Set.ncard_empty]

example : highlyCompositeCount 1 = 1 := by
  have h : {n : ℕ | n.IsHighlyComposite ∧ (n : ℝ) ≤ 1} = {1} := by
    ext n
    constructor
    · rintro ⟨hn, hle⟩
      exact le_antisymm (by exact_mod_cast hle) hn.1
    · rintro (rfl : n = 1)
      simp [Nat.IsHighlyComposite]
  rw [highlyCompositeCount, h, Set.ncard_singleton]
