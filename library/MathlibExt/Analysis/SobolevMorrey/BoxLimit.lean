/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SobolevMorrey.BoxAverage
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Convergence of signed local averages

At Lebesgue points it suffices to bound the absolute kernel by a constant times the
reciprocal volume of a shrinking ball. Only the values of the input are extended by zero;
no derivative of that extension is used.
-/

namespace MathlibExt.Analysis.BoxKernel

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {K u : E n → ℝ} {R C h : ℝ}

private def weight (K : E n → ℝ) (x : E n) (h : ℝ) (y : E n) :=
  (h ^ n)⁻¹ * K (h⁻¹ • (y - x))

private lemma avg_weight (hΩ : MeasurableSet Ω) (K u : E n → ℝ) (h : ℝ) (x : E n) :
    avg Ω h K u x = ∫ y, weight K x h y • Ω.indicator u y := by
  rw [avg, ← integral_indicator hΩ, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Ω <;> simp [hy, weight, smul_eq_mul]
  ring

private lemma weight_integral (hm : ∫ v, K v = 1) (x : E n) (hh : 0 < h) :
    ∫ y, weight K x h y = 1 := by
  unfold weight
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => K (h⁻¹ • y)) x,
    Measure.integral_comp_inv_smul_of_nonneg volume K hh.le, finrank_euclideanSpace_fin,
    smul_eq_mul, hm, mul_one, inv_mul_cancel₀ (pow_ne_zero _ hh.ne')]

private lemma weight_support (hs : tsupport K ⊆ closedBall 0 R) (x : E n) (hh : 0 < h) :
    Function.support (weight K x h) ⊆ closedBall x (h * R) := by
  intro y hy
  have hK : K (h⁻¹ • (y - x)) ≠ 0 := right_ne_zero_of_mul hy
  have hmem := hs (subset_tsupport K (show h⁻¹ • (y - x) ∈ Function.support K from hK))
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hh), inv_mul_le_iff₀ hh] at hmem
  rwa [mem_closedBall, dist_eq_norm]

private lemma weight_bound (hc : ∀ v, ‖K v‖ ≤ C) (hr : 0 < R) (x y : E n) (hh : 0 < h) :
    |weight K x h y| ≤ C * (R ^ n * volume.real (ball (0 : E n) 1)) /
      volume.real (closedBall x (h * R)) := by
  have hb : 0 < volume.real (ball (0 : E n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  rw [weight, abs_mul, abs_of_pos (by positivity : 0 < (h ^ n)⁻¹),
    Measure.addHaar_real_closedBall volume x (mul_pos hh hr).le, finrank_euclideanSpace_fin,
    mul_pow, mul_assoc (h ^ n)]
  rw [mul_div_mul_right _ _ (by positivity : R ^ n * volume.real (ball (0 : E n) 1) ≠ 0),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hc (h⁻¹ • (y - x)))
    (by positivity)

/-- For a measurable domain, a square-integrable input and a continuous compactly supported
kernel of integral one, `avg` converges to the input almost everywhere on the domain as the
scale tends to zero through positive values. This is the signed-kernel version of
`tendsto_integral_smul_of_tendsto_average_norm_sub` at Lebesgue points. -/
public theorem ae_tendsto_avg (hΩ : MeasurableSet Ω) (hu : MemLp u 2 (volume.restrict Ω))
    (hs : Continuous K) (hc : HasCompactSupport K) (hm : ∫ v, K v = 1) :
    ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun h => avg Ω h K u x) (𝓝[>] 0) (𝓝 (u x)) := by
  obtain ⟨R, hr⟩ := hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hs
  let A := max 1 R
  have ha : 0 < A := lt_of_lt_of_le one_pos (le_max_left ..)
  have hk : tsupport K ⊆ closedBall 0 A := hr.trans (closedBall_subset_closedBall (le_max_right ..))
  have hf := ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hu).locallyIntegrable
    (by norm_num)
  have ht : Tendsto (fun h : ℝ => h * A) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.mul_const A
    · filter_upwards [self_mem_nhdsWithin] with h hh using mul_pos hh ha
  filter_upwards [ae_restrict_mem hΩ,
    ae_restrict_of_ae (IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf 0)]
    with x hx hx'
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hlim := hx' (fun _ => x) _ ht (Eventually.of_forall fun h => by simp)
  simp only [avg_weight hΩ]
  rw [← Set.indicator_of_mem hx u]
  exact tendsto_integral_smul_of_tendsto_average_norm_sub
    (C * (A ^ n * volume.real (ball (0 : E n) 1))) hlim
    (Eventually.of_forall fun _ => hf.integrableOn_isCompact (isCompact_closedBall ..))
    (tendsto_const_nhds.congr' (hp.mono fun _ hh => (weight_integral hm x hh).symm))
    (hp.mono fun _ hh => weight_support hk x hh)
    (hp.mono fun _ hh y => weight_bound hC ha x y hh)

end

end MathlibExt.Analysis.BoxKernel
