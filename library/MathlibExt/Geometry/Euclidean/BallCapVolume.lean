/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-!
# Relative volume of a Euclidean ball cap

After translating the cutting hyperplane to the origin, the cap and its negative are
disjoint subsets of the same smaller ball. This accounts for the factor of one half.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace InnerProductSpace

/-- The relative Haar volume of a cap of the closed unit ball is at most
`(1 - h²)^(dim / 2) / 2`.
The ambient space is a finite-dimensional real inner product space.
Its measurable sets are the Borel sets.
The measure `μ` is additive Haar measure.
The cap normal `u` has norm one.
The height satisfies `0 ≤ h`.
The height satisfies `h ≤ 1`.
Points on the cutting hyperplane are excluded from the cap.
Appendix B uses Euclidean volume and `0 < h < 1`. The bound for arbitrary additive Haar
normalization and both endpoint heights `h = 0` and `h = 1` is derived here.
Sources: Tyukin et al., *High-Dimensional Brain*, Appendix B, bound preceding (33),
https://doi.org/10.1007/s11538-018-0415-5. -/
theorem unitBall_cap_volume_ratio_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [Measure.IsAddHaarMeasure μ] (u : E) (hu : ‖u‖ = 1) {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1) :
    μ.real (closedBall 0 1 ∩ {x | h < ⟪u, x⟫_ℝ}) / μ.real (closedBall 0 1) ≤
      (1 - h ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2) / 2 := by
  let C := closedBall (0 : E) 1 ∩ {x | h < ⟪u, x⟫_ℝ}
  let S := (h • u + ·) ⁻¹' C
  let T := (fun x : E => -x) ⁻¹' S
  let B := closedBall (0 : E) (Real.sqrt (1 - h ^ 2))
  have hr : 0 ≤ 1 - h ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (by linarith : 0 ≤ 1 + h)]
  have huu : ⟪u, u⟫_ℝ = 1 := by simp [hu]
  have hS (x : E) (hx : x ∈ S) : 0 < ⟪u, x⟫_ℝ ∧ x ∈ B := by
    obtain ⟨hball, hcut⟩ := hx
    change h < ⟪u, h • u + x⟫_ℝ at hcut
    rw [inner_add_right, real_inner_smul_right, huu, mul_one] at hcut
    have hpos : 0 < ⟪u, x⟫_ℝ := by linarith
    have hnorm : ‖h • u + x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hball
    have hsq := norm_add_sq_real (h • u) x
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h₀, hu, mul_one, real_inner_smul_left] at hsq
    refine ⟨hpos, ?_⟩
    change dist x 0 ≤ _
    rw [dist_zero_right]
    exact (Real.le_sqrt (norm_nonneg _) hr).mpr (by
      nlinarith [sq_le_sq' (by linarith [norm_nonneg (h • u + x)] : -1 ≤ ‖h • u + x‖) hnorm,
        mul_nonneg h₀ hpos.le])
  have hdis : Disjoint S T := Set.disjoint_left.mpr fun x hx hy => by
    have hn := (hS (-x) hy).1
    rw [inner_neg_right] at hn
    linarith [(hS x hx).1]
  have hsub : S ∪ T ⊆ B := by
    rintro x (hx | hx)
    · exact (hS x hx).2
    · simpa [B, Metric.mem_closedBall, dist_zero_right] using (hS (-x) hx).2
  have hmC : MeasurableSet C := measurableSet_closedBall.inter
    (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet
  have hmS : MeasurableSet S := (measurable_const.add measurable_id) hmC
  have hfin : μ B ≠ ⊤ := measure_closedBall_lt_top.ne
  have sumle := measureReal_mono (μ := μ) hsub hfin
  rw [measureReal_union hdis (measurable_neg hmS)
    (measure_ne_top_of_subset (subset_union_left.trans hsub) hfin)
    (measure_ne_top_of_subset (subset_union_right.trans hsub) hfin)] at sumle
  have hT : μ.real T = μ.real S := by
    apply congrArg ENNReal.toReal
    simpa [T, abs_inv, abs_pow] using
      Measure.addHaar_preimage_smul μ (r := (-1 : ℝ)) (by norm_num) S
  have hSC : μ.real S = μ.real C := congrArg ENNReal.toReal (measure_preimage_add μ (h • u) C)
  have hB := Measure.addHaar_real_closedBall' μ (0 : E) (Real.sqrt_nonneg (1 - h ^ 2))
  have hV : 0 < μ.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ one_pos).ne' measure_closedBall_lt_top.ne
  rw [Real.rpow_div_two_eq_sqrt _ hr, Real.rpow_natCast, div_le_iff₀ hV]
  change μ.real C ≤ _
  change μ.real B = _ at hB
  rw [hT, hSC, hB] at sumle
  linarith

end InnerProductSpace
