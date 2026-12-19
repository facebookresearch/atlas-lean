/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ergodic.InvariantCoverRecurrence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Recurrence for reflection on the infinite-measure real line -/

open MeasureTheory Set Filter
open scoped Topology

example : ∀ᵐ x : ℝ, ∀ U ∈ 𝓝 x, ∃ᶠ n in atTop, (fun r : ℝ ↦ -r)^[n] x ∈ U := by
  have hf : MeasurePreserving (fun r : ℝ ↦ -r) volume volume := Measure.measurePreserving_neg _
  apply hf.ae_frequently_mem_nhds_of_invariant_cover (fun k ↦ Icc (-(k : ℝ)) k)
  · intro k; exact measurableSet_Icc
  · intro k; exact isCompact_Icc.measure_ne_top
  · intro k; ext x; simp [and_comm]
  · intro x
    obtain ⟨k, hk⟩ := exists_nat_ge |x|
    exact ⟨k, (abs_le.mp hk)⟩
