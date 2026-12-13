/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.CappedDistance
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Distances, convergence and boundedness for a capped real metric -/

open Filter Set Topology MetricSpace

namespace CappedDistanceTest

private noncomputable abbrev cappedReal := Real.metricSpace.capped 1 zero_lt_one

-- Distances below the cap are unchanged, while distant points have distance exactly one.
example : cappedReal.dist 0 (1 / 2) = 1 / 2 ∧ cappedReal.dist 0 4 = 1 := by
  change min 1 (dist (0 : ℝ) (1 / 2)) = 1 / 2 ∧ min 1 (dist (0 : ℝ) 4) = 1
  norm_num [Real.dist_eq, min_def]

private noncomputable def r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
private lemma full_limit : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private lemma capped_limit :
    Tendsto r atTop (@nhds _ cappedReal.toUniformSpace.toTopologicalSpace 0) :=
  (tendsto_capped_iff Real.metricSpace 1 zero_lt_one r 0).mpr full_limit

example : Tendsto r atTop (𝓝 0) :=
  (tendsto_capped_iff Real.metricSpace 1 zero_lt_one r 0).mp capped_limit

example : @Bornology.IsBounded ℝ cappedReal.toBornology (univ : Set ℝ) :=
  isBounded_capped Real.metricSpace 1 zero_lt_one univ

-- Not even a subsequence of the counterexample can converge in the ordinary real metric.
example : ∃ u : ℕ → ℝ, @Bornology.IsBounded ℝ cappedReal.toBornology (range u) ∧
    ∀ (a : ℝ) (i : ℕ → ℕ), StrictMono i → ¬ Tendsto (u ∘ i) atTop (𝓝 a) := by
  obtain ⟨u, hb, hnone⟩ := exists_bounded_no_convergent_subsequence_capped_real
  exact ⟨u, hb, fun a i hi h ↦ hnone ⟨a, i, hi,
    (tendsto_capped_iff Real.metricSpace 1 zero_lt_one _ _).mpr h⟩⟩

end CappedDistanceTest
