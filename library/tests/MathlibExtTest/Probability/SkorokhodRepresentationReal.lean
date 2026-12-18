/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SkorokhodRepresentationReal
import MathlibExt.Probability.CdfContinuityPoints

/-!
# Tests for the Skorokhod representation on the real line

The distribution functions of the point masses at $1/(n+1)$ converge to that of the point mass at
$0$ at every $y \ne 0$, the continuity points of the limit, but not at the jump $y = 0$, where they
all vanish while the limit is $1$. The representation applies, and the quantile functions of the
point masses have the right distribution functions under Lebesgue measure on $[0, 1]$.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology

namespace MathlibExtTest.Probability.SkorokhodRepresentationReal

/-- The distribution function of the point mass at `c`. -/
private noncomputable abbrev pointCdf (c : ℝ) : StieltjesFunction ℝ := cdf (Measure.dirac c)

private theorem isDistributionFunction_pointCdf (c : ℝ) : IsDistributionFunction (pointCdf c) :=
  ⟨tendsto_cdf_atBot _, tendsto_cdf_atTop _⟩

private theorem pointCdf_of_le {c y : ℝ} (h : c ≤ y) : pointCdf c y = 1 := by
  rw [pointCdf, cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  simp [h]

private theorem pointCdf_of_lt {c y : ℝ} (h : y < c) : pointCdf c y = 0 := by
  rw [pointCdf, cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  simp [not_le.2 h]

private theorem pointCdf_apply (c y : ℝ) : pointCdf c y = if c ≤ y then 1 else 0 := by
  by_cases h : c ≤ y
  · simp [h, pointCdf_of_le h]
  · simp [h, pointCdf_of_lt (not_le.1 h)]

-- The limit jumps at `0`, so it is not continuous there: the point mass at `0` charges `{0}`.
private theorem not_continuousAt_pointCdf_zero : ¬ ContinuousAt (pointCdf 0) 0 := by
  rw [pointCdf,
    MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero]
  simp

-- The distribution functions of the point masses at `1 / (n + 1)` converge to that of the point
-- mass at `0` at every continuity point of the limit.
private theorem tendsto_pointCdf (y : ℝ) (hy : ContinuousAt (pointCdf 0) y) :
    Tendsto (fun n : ℕ => pointCdf (1 / ((n : ℝ) + 1)) y) atTop (𝓝 (pointCdf 0 y)) := by
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · have h0 : ∀ n : ℕ, pointCdf (1 / ((n : ℝ) + 1)) y = 0 := fun n =>
      pointCdf_of_lt (lt_of_lt_of_le hneg (by positivity))
    simp only [h0, pointCdf_of_lt hneg]
    exact tendsto_const_nhds
  · exact absurd hy not_continuousAt_pointCdf_zero
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
    rw [pointCdf_of_le hpos.le]
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact (pointCdf_of_le (le_trans hle hN.le)).symm

-- At the jump `0` the distribution functions do not converge: they all vanish there, while the
-- limit is `1`.
example : ¬ Tendsto (fun n : ℕ => pointCdf (1 / ((n : ℝ) + 1)) 0) atTop (𝓝 (pointCdf 0 0)) := by
  have h : ∀ n : ℕ, pointCdf (1 / ((n : ℝ) + 1)) 0 = 0 := fun n => pointCdf_of_lt (by positivity)
  simp only [h, pointCdf_of_le (le_refl (0 : ℝ))]
  intro h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1).symm

-- The representation applies.
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    ∃ (Y : ℕ → Ω → ℝ) (Yinf : Ω → ℝ), (∀ n, Measurable (Y n)) ∧ Measurable Yinf ∧
      (∀ n y, P.real {ω | Y n ω ≤ y} = if 1 / ((n : ℝ) + 1) ≤ y then 1 else 0) ∧
      (∀ y, P.real {ω | Yinf ω ≤ y} = if (0 : ℝ) ≤ y then 1 else 0) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Yinf ω)) := by
  simpa only [pointCdf_apply] using
    skorokhod_representation_real (fun n : ℕ => pointCdf (1 / ((n : ℝ) + 1))) (pointCdf 0)
      (fun n => isDistributionFunction_pointCdf _) (isDistributionFunction_pointCdf 0)
      tendsto_pointCdf

-- Inverse transform sampling for a point mass: under Lebesgue measure on `[0, 1]`, the quantile
-- function of the point mass at `c` is at most `y` with probability `1` if `c ≤ y` and `0`
-- otherwise.
example (c y : ℝ) :
    (volume.restrict (Icc (0 : ℝ) 1)).real {u | cdfQuantile (pointCdf c).measure u ≤ y} =
      if c ≤ y then 1 else 0 := by
  rw [measureReal_cdfQuantile_le (isDistributionFunction_pointCdf c), pointCdf_apply]

end MathlibExtTest.Probability.SkorokhodRepresentationReal
