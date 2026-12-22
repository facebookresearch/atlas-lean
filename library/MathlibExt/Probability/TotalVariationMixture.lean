/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.TotalVariationDistance

import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Ring

/-!
# Total variation of probability mixtures

The total variation distance from a mixture of two finite measures (for instance probability
measures) to its first component is the distance between the components scaled by the weight of
the second component.
-/

public section

open MeasureTheory Set
open scoped unitInterval

namespace MathlibExt.Probability.TotalVariationDistance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Total variation from a mixture to its first component.** For finite measures `μ` and `ν`
(for instance probability measures) and a weight `r ∈ [0,1]`, the distance from
$(1-r)\mu + r\nu$ to $\mu$ is $r$ times the distance from $\nu$ to $\mu$. -/
theorem totalVariationDist_mixture_left (μ ν : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (r : I) :
    totalVariationDist (unitInterval.toNNReal (σ r) • μ + unitInterval.toNNReal r • ν) μ =
      (r : ℝ) * totalVariationDist ν μ := by
  let f := fun s : {s : Set Ω // MeasurableSet s} => |ν.real s.1 - μ.real s.1|
  have hterm (s : Set Ω) :
      |(unitInterval.toNNReal (σ r) • μ + unitInterval.toNNReal r • ν).real s - μ.real s| =
        (r : ℝ) * |ν.real s - μ.real s| := by
    rw [measureReal_add_apply]
    simp only [measureReal_nnreal_smul_apply, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
    conv_rhs => rw [← abs_of_nonneg r.2.1, ← abs_mul]
    congr 1
    ring
  change (⨆ s : {s : Set Ω // MeasurableSet s},
    |(unitInterval.toNNReal (σ r) • μ + unitInterval.toNNReal r • ν).real s.1 - μ.real s.1|) =
      (r : ℝ) * ⨆ s, f s
  simp only [hterm]
  change (⨆ s, (r : ℝ) * f s) = (r : ℝ) * ⨆ s, f s
  rcases r.2.1.eq_or_lt with hr | hr
  · simp [← hr]
  have hbounded : BddAbove (range f) := by
    refine ⟨ν.real univ + μ.real univ, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ measureReal_nonneg).trans
          ((measureReal_mono (subset_univ _)).trans (le_add_of_nonneg_right measureReal_nonneg)),
       (sub_le_self _ measureReal_nonneg).trans
          ((measureReal_mono (subset_univ _)).trans (le_add_of_nonneg_left measureReal_nonneg))⟩
  exact ((OrderIso.mulLeft₀ (r : ℝ) hr).map_ciSup hbounded).symm

end MathlibExt.Probability.TotalVariationDistance
