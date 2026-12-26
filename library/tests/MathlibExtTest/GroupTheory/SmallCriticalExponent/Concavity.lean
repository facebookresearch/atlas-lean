/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SmallCriticalExponent.Concavity

open MathlibExt.LocalIncrement

-- In dimension one the trace hypothesis is empty, even for a constant function.
example : ∃ l : ℝ →L[ℝ] ℝ, ∃ R : ℝ, 0 < R ∧ ∀ c u : ℝ,
    Convex ℝ {x ∈ {x ∈ Metric.ball 0 R | c < (1 : ℝ)} | l x = u} := by
  obtain ⟨l, R, hR, h⟩ := stable_slices (f := fun _ : ℝ => 1) contDiff_const (by
    intro v w hv hw he
    rw [Real.inner_apply, mul_eq_zero] at he
    rcases he with rfl | rfl <;> simp_all)
  refine ⟨l, R, hR, ?_⟩
  simpa using (h (fun _ => 0) contDiff_const).self_of_nhds R le_rfl
