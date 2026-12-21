/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.Lebesgue.SplittingIntervals

open Set MeasureTheory

-- The compact set really can be chosen to avoid all rationals simultaneously.
example {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ K ⊆ U, IsCompact K ∧ 0 < volume K ∧ ∀ q : ℚ, (q : ℝ) ∉ K := by
  obtain ⟨K, hK, hc, hp⟩ := Real.exists_compact_pos_subset_sdiff_countable hU hne
    (countable_range ((↑) : ℚ → ℝ))
  exact ⟨K, hK.trans sdiff_subset, hc, hp, fun q h ↦ (hK h).2 (mem_range_self q)⟩

-- The nowhere-continuity assertion includes the unmodified indicator.
example : ∃ E : Set ℝ, MeasurableSet E ∧ ∀ x, ¬ ContinuousAt (E.indicator (1 : ℝ → ℝ)) x := by
  obtain ⟨E, hm, h⟩ := Real.exists_borel_indicator_ae_nowhere_continuous
  exact ⟨E, hm, h _ Filter.EventuallyEq.rfl⟩
