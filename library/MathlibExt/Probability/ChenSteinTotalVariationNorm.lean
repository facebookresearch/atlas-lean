/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

-- Gives the integrals of the statement the `NormedSpace ℝ ℝ` instance through `RCLike`, as the
-- Chen–Stein Poisson approximation module elaborates them.
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import MathlibExt.InformationTheory.MeasurePinsker
import MathlibExt.Probability.TotalVariationTestFunctions

/-!
# The two forms of the total variation norm for laws on `ℕ`

For probability measures `μ` and `ν` on `ℕ`, the supremum of `|∫ h dμ - ∫ h dν|` over the
functions `h : ℕ → ℝ` with `|h(w)| ≤ 1` for every `w` is Mathlib's total variation distance
`tvDist μ ν`, the total variation norm `‖μ - ν‖`, with values in `[0, 2]`.

## Main results

* `sSup_integral_eq_tvDist`: for probability measures `μ`, `ν` on `ℕ`, this supremum equals
  `tvDist μ ν`.

## Implementation notes

Every function on `ℕ` is measurable, so `isGreatest_integral_sub_integral`, stated for
probability measures on a measurable space, covers all of these functions: the greatest
difference `∫ h dμ - ∫ h dν` over them is `2 sup_B |μ(B) - ν(B)|`, which is `tvDist μ ν`
(`tvDist_eq_two_mul_totalVariationDist`). Applied to `-h`, the same bound controls
`∫ h dν - ∫ h dμ`, hence `|∫ h dμ - ∫ h dν|`.
-/

public section

open MeasureTheory

-- The full name is the one under which the Chen–Stein Poisson approximation page links it.
namespace WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted

/-- **The two forms of the total-variation norm agree** (Arratia, Goldstein and Gordon 1989,
p.11): for probability measures `μ`, `ν` on `ℕ`, the supremum of `|∫ h dμ - ∫ h dν|` over
`h : ℕ → ℝ` with `|h(w)| ≤ 1` for every `w` equals `tvDist μ ν`, which for probability measures
is `2 sup_A |μ(A) - ν(A)|` (`MeasurePinsker.tvDist_eq_two_mul_totalVariationDist`).

Source: Arratia, Goldstein and Gordon (1989), p.11. -/
theorem sSup_integral_eq_tvDist (μ ν : Measure ℕ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    sSup ((fun h : ℕ → ℝ => |∫ w, h w ∂μ - ∫ w, h w ∂ν|) '' {h | ∀ w, |h w| ≤ 1}) =
      tvDist μ ν := by
  have htv :=
    MathlibExt.InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist μ ν
  obtain ⟨⟨g, -, hg1, hg⟩, hub⟩ :=
    MathlibExt.Probability.TotalVariationDistance.isGreatest_integral_sub_integral
      (μ := μ) (ν := ν)
  -- Every function on `ℕ` is measurable, so the bound applies to each `h` with `|h| ≤ 1`.
  have hle (h : ℕ → ℝ) (hh : ∀ w, |h w| ≤ 1) : ∫ w, h w ∂μ - ∫ w, h w ∂ν ≤ tvDist μ ν :=
    (hub ⟨h, measurable_of_countable h, hh, rfl⟩).trans_eq htv.symm
  have hg' : ∫ w, g w ∂μ - ∫ w, g w ∂ν = tvDist μ ν := hg.symm.trans htv.symm
  refine IsGreatest.csSup_eq ⟨⟨g, hg1, ?_⟩, ?_⟩
  · dsimp only
    rw [hg', abs_of_nonneg tvDist_nonneg]
  · rintro _ ⟨h, hh, rfl⟩
    have hneg := hle (fun w => -h w) fun w => (abs_neg (h w)).trans_le (hh w)
    simp only [integral_neg] at hneg
    exact abs_le.2 ⟨by linarith, hle h hh⟩

end WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted
