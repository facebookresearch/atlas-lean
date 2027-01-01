/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Distributions.Exponential
public import MathlibExt.Probability.BranchingProcess.GaltonWatson
import MathlibExt.Probability.Distributions.Gamma
public import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# Unit-level reproduction from a spatial transmission kernel

Expected secondary counts for a finite set of units, the homogeneous planar approximation
and its Poisson branching threshold. The approximation is not a survival criterion for a
spatial epidemic with depletion.
-/

open MeasureTheory ProbabilityTheory Filter Set Real
open MathlibExt.Probability.GaltonWatson
open scoped Topology ENNReal NNReal

namespace Domains.Biology.Epidemiology.SpatialTransmission

private lemma gamma_average {s T c : ℝ} (hs : 0 ≤ s) (hT : 0 < T) (hc : 0 < c) :
    (∫ t, 1 - exp (-s * t) ∂gammaMeasure c (c / T)) = 1 - (1 + s * T / c) ^ (-c) := by
  have hr := div_pos hc hT
  have ht : -s < c / T := lt_of_le_of_lt (neg_nonpos.mpr hs) hr
  have := isProbabilityMeasure_gammaMeasure hc hr
  rw [integral_sub (integrable_const _) (integrable_exp_mul_gammaMeasure hc hr ht),
    integral_const, probReal_univ, one_smul]
  change 1 - mgf id (gammaMeasure c (c / T)) (-s) = _
  have h : c / T / (c / T - -s) = (1 + s * T / c)⁻¹ := by
    rw [sub_neg_eq_add]
    field_simp
  rw [mgf_gammaMeasure_of_lt hc hr ht, h, Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity)]

private lemma poisson_survival (r : ℝ≥0) :
    extinctionProb (poissonMeasure r) < 1 ↔ 1 < (r : ℝ) := by
  have h1 : poissonMeasure r {1} ≠ 1 := by
    intro h
    have h0 := measure_mono (μ := poissonMeasure r) (show {0} ⊆ ({1} : Set ℕ)ᶜ by simp)
    rw [(prob_compl_eq_zero_iff (measurableSet_singleton _)).mpr h,
      poissonMeasure_singleton] at h0
    exact (not_lt_of_ge h0) (by positivity)
  have hm : mean (poissonMeasure r) = ENNReal.ofReal (r : ℝ) := by
    have he := ofReal_integral_eq_lintegral_ofReal (integrable_natCast_poissonMeasure r)
      (ae_of_all _ fun n => Nat.cast_nonneg n)
    simpa only [integral_natCast_poissonMeasure, ENNReal.ofReal_natCast, mean] using he.symm
  rw [lt_iff_le_and_ne, and_iff_right (isLeast_extinctionProb _).1.1.2,
    ne_eq, extinctionProb_eq_one_iff _ h1, not_le, hm, ENNReal.one_lt_ofReal]

private lemma radial_integral (p : ℝ → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin 2), p ‖x‖) = 2 * π * ∫ r in Ioi (0 : ℝ), r * p r := by
  rw [integral_fun_norm_addHaar volume p]
  simp [measureReal_def, EuclideanSpace.volume_ball_fin_two, Real.pi_pos.le, smul_eq_mul,
    two_smul, two_mul, add_mul]

private lemma kernel_integrable {b d α : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (ha : 2 < α) :
    IntegrableOn (fun r : ℝ => b / (1 + (r / d) ^ α) * r) (Ioi 0) := by
  have ha' : 0 ≤ α := by linarith
  have hcont : ContinuousOn (fun r : ℝ => b / (1 + (r / d) ^ α) * r) (Icc 0 1) := by
    apply ContinuousOn.mul _ continuousOn_id
    apply continuousOn_const.div
    · fun_prop
    · intro r hr
      have := hr.1
      positivity
  refine IntegrableOn.mono_set (t := Icc 0 1 ∪ Ioi 1) (integrableOn_union.mpr
    ⟨hcont.integrableOn_Icc, ?_⟩) ?_
  · have ht := integrableOn_Ioi_rpow_of_lt (show 1 - α < -1 by linarith) zero_lt_one
    refine (ht.const_mul (b * d ^ α)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := lt_trans zero_lt_one hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ b / (r / d) ^ α * r := by
        gcongr
        exact le_add_of_nonneg_left zero_le_one
      _ = _ := by
        rw [Real.div_rpow hr'.le hd.le, Real.rpow_sub hr', Real.rpow_one]
        rw [div_div_eq_mul_div]
        ring
  · intro r hr
    exact (le_or_gt r 1).imp_left fun h => ⟨le_of_lt hr, h⟩

/-- **Unit-level reproduction from a transmission kernel.** For a source `i` in a finite planar
configuration, each other unit has a unit exponential clock on the cumulative hazard scale.
`R μ` is the expected count of clocks reached during a common nonnegative duration of law `μ`.
The result gives the pair probability, the sum for `R` (empty for a lone unit), its gamma
formula at shape `c` and rate `c / T` for positive mean `T`, the fixed-duration limit and the
exponential special case. Only nonnegative distances are used.

For a fixed duration and integrable radial weight, the homogeneous approximation integrates
against constant planar density. For positive radial mass, the reciprocal effective area is
the critical density for survival from one ancestor in the Poisson Galton–Watson approximation.
The final clause gives the value at zero, half-height and radial integrability of the power-law
kernel with nonnegative height, positive length scale and exponent above two.

Derived here from the ATLAS page *Unit-level reproduction number from a transmission kernel*. -/
public theorem unitLevelReproduction {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n)
    (h : ℝ → ℝ) (hh : ∀ r, 0 ≤ r → 0 ≤ h r) (T : ℝ) (hT : 0 < T) :
    let J := Finset.univ.erase i
    let s := fun j => h (dist (x i) (x j))
    let clocks := Measure.pi (fun _ : Fin n => expMeasure 1)
    let hit := fun (j : Fin n) (t : ℝ) => {w : Fin n → ℝ | w j ≤ s j * t}
    let R := fun μ : Measure ℝ => ∫ t, ∫ w, ∑ j ∈ J,
      (hit j t).indicator (1 : (Fin n → ℝ) → ℝ) w ∂clocks ∂μ
    let p := fun r => 1 - exp (-h r * T)
    let A := 2 * π * ∫ r in Ioi (0 : ℝ), r * p r
    let planar := fun ρ : ℝ => ρ * ∫ y : EuclideanSpace ℝ (Fin 2), p ‖y‖
    (∀ j ∈ J, ∀ t : ℝ, 0 ≤ t → clocks.real (hit j t) = 1 - exp (-s j * t)) ∧
    (∀ μ : Measure ℝ, IsProbabilityMeasure μ → (∀ᵐ t ∂μ, 0 ≤ t) →
      R μ = ∑ j ∈ J, ∫ t, 1 - exp (-s j * t) ∂μ) ∧
    (∀ c : ℝ, 0 < c → R (gammaMeasure c (c / T)) =
      ∑ j ∈ J, (1 - (1 + s j * T / c) ^ (-c))) ∧
    R (Measure.dirac T) = ∑ j ∈ J, (1 - exp (-s j * T)) ∧
    Tendsto (fun c => R (gammaMeasure c (c / T))) atTop (𝓝 (R (Measure.dirac T))) ∧
    R (expMeasure (1 / T)) = ∑ j ∈ J, s j * T / (1 + s j * T) ∧
    (IntegrableOn (fun r => r * p r) (Ioi 0) →
      Integrable (fun y : EuclideanSpace ℝ (Fin 2) => p ‖y‖) ∧
      ∀ ρ : ℝ, 0 ≤ ρ → planar ρ = ρ * A ∧ (0 < A →
        (planar ρ = 1 ↔ ρ = A⁻¹) ∧
        (extinctionProb (poissonMeasure (planar ρ).toNNReal) < 1 ↔ A⁻¹ < ρ))) ∧
    (∀ b d α : ℝ, 0 ≤ b → 0 < d → 2 < α →
      let k := fun r : ℝ => b / (1 + (r / d) ^ α)
      k 0 = b ∧ k d = b / 2 ∧ IntegrableOn (fun r => k r * r) (Ioi 0)) := by
  intro J s clocks hit R p A planar
  have hclock := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by exact zero_lt_one)
  have hs (j) : 0 ≤ s j := hh _ dist_nonneg
  have hhit (j) (t : ℝ) (ht : 0 ≤ t) : clocks.real (hit j t) = 1 - exp (-s j * t) := by
    have hmap := measurePreserving_eval (fun _ : Fin n => expMeasure 1) j
    change clocks.real (Function.eval j ⁻¹' Iic (s j * t)) = _
    rw [hmap.measureReal_preimage measurableSet_Iic.nullMeasurableSet, ← cdf_eq_real,
      cdf_expMeasure_eq zero_lt_one, ite_eq_left (mul_nonneg (hs j) ht), one_mul, neg_mul]
  have hsum (μ : Measure ℝ) [IsProbabilityMeasure μ] (ht : ∀ᵐ t ∂μ, 0 ≤ t) :
      R μ = ∑ j ∈ J, ∫ t, 1 - exp (-s j * t) ∂μ := by
    have hm (j t) : MeasurableSet (hit j t) := measurableSet_le (measurable_pi_apply j)
      measurable_const
    have hi (j) : Integrable (fun t => 1 - exp (-s j * t)) μ := by
      refine Integrable.of_bound (by fun_prop) 1 ?_
      filter_upwards [ht] with t ht'
      have he := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hs j)) ht')
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he)]
      exact sub_le_self _ (exp_pos _).le
    rw [← integral_finsetSum J (fun j _ => hi j)]
    apply integral_congr_ae
    filter_upwards [ht] with t ht'
    refine (integral_finsetSum J (μ := clocks) (fun j _ =>
      (integrable_const (1 : ℝ)).indicator (hm j t))).trans ?_
    exact Finset.sum_congr rfl fun j _ => (integral_indicator_one (hm j t)).trans (hhit j t ht')
  have hgamma (c : ℝ) (hc : 0 < c) : R (gammaMeasure c (c / T)) =
      ∑ j ∈ J, (1 - (1 + s j * T / c) ^ (-c)) := by
    have := isProbabilityMeasure_gammaMeasure hc (div_pos hc hT)
    rw [hsum _ (ae_nonneg_gammaMeasure _ _)]
    exact Finset.sum_congr rfl fun j _ => gamma_average (hs j) hT hc
  have hfixed : R (Measure.dirac T) = ∑ j ∈ J, (1 - exp (-s j * T)) := by
    rw [hsum _ (by simp [hT.le])]
    simp only [integral_dirac]
  refine ⟨fun j _ => hhit j, fun μ _ => hsum μ, hgamma, hfixed, ?_, ?_, ?_, ?_⟩
  · rw [hfixed]
    refine Tendsto.congr' ?_ (tendsto_finsetSum J
      (f := fun j c => 1 - (1 + s j * T / c) ^ (-c)) ?_)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc using (hgamma c hc).symm
    · intro j _
      have ht := (Real.tendsto_one_add_div_rpow_exp (s j * T)).inv₀ (exp_pos _).ne'
      rw [neg_mul, Real.exp_neg]
      refine (tendsto_const_nhds.sub ht).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      have := hs j
      rw [Real.rpow_neg (by positivity)]
  · rw [expMeasure, hgamma 1 zero_lt_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hs j
    rw [div_one, Real.rpow_neg (by positivity), Real.rpow_one]
    field_simp
    ring
  · intro hi
    refine ⟨?_, fun ρ hρ => ?_⟩
    · rw [integrable_fun_norm_addHaar volume (f := p)]
      simpa [smul_eq_mul] using hi
    · have he : planar ρ = ρ * A := congrArg (ρ * ·) (radial_integral p)
      refine ⟨he, fun hA => ?_⟩
      rw [poisson_survival, he, Real.coe_toNNReal _ (mul_nonneg hρ hA.le),
        inv_lt_iff_one_lt_mul₀ hA, ← one_div, eq_div_iff hA.ne']
      exact ⟨Iff.rfl, Iff.rfl⟩
  · intro b d α hb hd ha k
    refine ⟨?_, ?_, kernel_integrable hb hd ha⟩
    · simp [k, Real.zero_rpow (show α ≠ 0 by linarith)]
    · simp [k, div_self hd.ne', one_add_one_eq_two]

end Domains.Biology.Epidemiology.SpatialTransmission
