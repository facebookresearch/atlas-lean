/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.Euclidean.BallCapVolume
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Selectivity of a linear threshold neuron

A stimulus is detected strictly above the threshold; equality counts as silence. Fixing a
relevant stimulus leaves the background law unchanged, since the samples are independent.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set NormedSpace
open scoped InnerProductSpace ENNReal

namespace ThresholdNeuron

local notation "V" n:arg => EuclideanSpace ℝ (Fin n)

/-- In dimension `n`, the stimulus law is Lebesgue measure restricted to the closed unit ball
and divided by its volume.
Sources: Tyukin et al., *High-Dimensional Brain*, Theorem 1,
https://doi.org/10.1007/s11538-018-0415-5. -/
noncomputable def stimulusLaw (n : ℕ) : Measure (V n) :=
  ProbabilityTheory.cond volume (closedBall 0 1)

/-- Normalizing Lebesgue measure on the closed unit ball gives total mass one in every dimension.
Sources: Tyukin et al., *High-Dimensional Brain*, Theorem 1,
https://doi.org/10.1007/s11538-018-0415-5. -/
instance instIsProbabilityMeasureStimulusLaw (n : ℕ) : IsProbabilityMeasure (stimulusLaw n) :=
  cond_isProbabilityMeasure_of_finite (measure_closedBall_pos volume _ one_pos).ne'
    measure_closedBall_lt_top.ne

private theorem stimulusLaw_real (n : ℕ) (s : Set (V n)) :
    (stimulusLaw n).real s = volume.real (closedBall 0 1 ∩ s) /
      volume.real (closedBall (0 : V n) 1) := by
  simp [measureReal_def, stimulusLaw, cond_apply measurableSet_closedBall, ENNReal.toReal_mul,
    div_eq_inv_mul]

private theorem silent_probability {n : ℕ} (M : ℕ) (w : V n) {θ h : ℝ} (hw : w ≠ 0)
    (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (hcut : h * ‖w‖ ≤ θ) :
    (1 - (1 - h ^ 2) ^ ((n : ℝ) / 2) / 2) ^ M ≤
      (Measure.pi fun _ : Fin M => stimulusLaw n).real {xs | ∀ i, ⟪w, xs i⟫_ℝ ≤ θ} := by
  let A := {x : V n | θ < ⟪w, x⟫_ℝ}
  have hA : MeasurableSet A := (isOpen_lt continuous_const
    (continuous_const.inner continuous_id)).measurableSet
  have hsub : A ⊆ {x | h < ⟪normalize w, x⟫_ℝ} := by
    intro x hx
    change θ < ⟪w, x⟫_ℝ at hx
    change h < ⟪normalize w, x⟫_ℝ
    rw [NormedSpace.normalize, real_inner_smul_left, ← div_eq_inv_mul]
    exact (lt_div_iff₀ (norm_pos_iff.mpr hw)).2 (hcut.trans_lt hx)
  have hcap := InnerProductSpace.unitBall_cap_volume_ratio_le volume (normalize w)
    (norm_normalize hw) h₀ h₁
  rw [finrank_euclideanSpace, Fintype.card_fin] at hcap
  have hle := (measureReal_mono (μ := stimulusLaw n) hsub).trans
    ((stimulusLaw_real n _).le.trans hcap)
  have hbase := Real.rpow_le_one (show 0 ≤ 1 - h ^ 2 by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (by linarith : 0 ≤ 1 + h)])
    (by linarith [sq_nonneg h] : 1 - h ^ 2 ≤ 1) (show 0 ≤ (n : ℝ) / 2 by positivity)
  have hsil : 1 - (1 - h ^ 2) ^ ((n : ℝ) / 2) / 2 ≤ (stimulusLaw n).real Aᶜ := by
    rw [measureReal_compl hA]
    simpa using sub_le_sub_left hle 1
  have heq : {xs : Fin M → V n | ∀ i, ⟪w, xs i⟫_ℝ ≤ θ} = univ.pi (fun _ => Aᶜ) := by
    ext xs
    simp [Set.mem_pi, A]
  rw [heq, measureReal_def, Measure.pi_pi]
  simpa [measureReal_def] using pow_le_pow_left₀ (by linarith :
    0 ≤ 1 - (1 - h ^ 2) ^ ((n : ℝ) / 2) / 2) hsil M

/-- The probability of detecting the relevant stimulus and remaining silent on all backgrounds
is at least `(1 - (1 - (θ / ‖w‖)²)^(n / 2) / 2)^M`.
The weights `w` and threshold `θ` are fixed.
The threshold is positive.
The threshold is strictly less than `‖w‖`.
The relevant stimulus `x` satisfies `θ < ⟪w, x⟫`.
The `M` background stimuli are independent uniform draws from the closed unit ball in dimension `n`.
Sources: Tyukin et al., *High-Dimensional Brain*, Theorem 1(1), (15),
https://doi.org/10.1007/s11538-018-0415-5. -/
theorem selectivity_probability_ge {n : ℕ} (M : ℕ) (w x : V n) {θ : ℝ}
    (hθ : 0 < θ) (hw : θ < ‖w‖) (hx : θ < ⟪w, x⟫_ℝ) :
    (1 - (1 - (θ / ‖w‖) ^ 2) ^ ((n : ℝ) / 2) / 2) ^ M ≤
      (Measure.pi fun _ : Fin M => stimulusLaw n).real
        {xs | θ < ⟪w, x⟫_ℝ ∧ ∀ i, ⟪w, xs i⟫_ℝ ≤ θ} := by
  simp only [hx, true_and]
  have hp := hθ.trans hw
  exact silent_probability M w (norm_pos_iff.mp hp) (div_nonneg hθ.le hp.le)
    (div_le_one_of_le₀ hw.le hp.le) (by rw [div_mul_cancel₀ _ hp.ne'])

/-- For a relevant stimulus `x` and radius `D`, the parameter cylinder consists of weights
within distance strictly less than `D` of the normalized stimulus and thresholds in the closed
interval `[‖x‖ - 2D, ‖x‖ - D]`. At `x = 0` the normalized vector is taken to be zero.
Sources: Tyukin et al., *High-Dimensional Brain*, (16),
https://doi.org/10.1007/s11538-018-0415-5. -/
noncomputable def parameterCylinder {n : ℕ} (x : V n) (D : ℝ) : Set (V n × ℝ) :=
  ball (normalize x) D ×ˢ Icc (‖x‖ - 2 * D) (‖x‖ - D)

/-- Every parameter pair in the cylinder detects the relevant stimulus strictly.
The relevant stimulus `x` lies in the closed unit ball.
The radius `D` is positive.
The norm of `x` exceeds `D`.
The weights and threshold belong to `parameterCylinder x D`.
Sources: Tyukin et al., *High-Dimensional Brain*, Theorem 1(2), Appendix B,
https://doi.org/10.1007/s11538-018-0415-5. -/
theorem detects_of_mem_parameterCylinder {n : ℕ} {x w : V n} {D θ : ℝ}
    (hx : ‖x‖ ≤ 1) (hD : 0 < D) (hr : D < ‖x‖) (hp : (w, θ) ∈ parameterCylinder x D) :
    θ < ⟪w, x⟫_ℝ := by
  obtain ⟨hball, _, hθ⟩ := hp
  have hw : ‖w - normalize x‖ < D := by simpa [Metric.mem_ball, dist_eq_norm] using hball
  have hx' := hD.trans hr
  have hi : ⟪normalize x, x⟫_ℝ = ‖x‖ := by
    rw [NormedSpace.normalize, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have he := (abs_le.mp (abs_real_inner_le_norm (w - normalize x) x)).1
  rw [inner_sub_left, hi] at he
  have hlt := (mul_lt_mul_of_pos_right hw hx').trans_le (mul_le_of_le_one_right hD.le hx)
  change θ ≤ ‖x‖ - D at hθ
  linarith

/-- The parameter cylinder has positive product Lebesgue volume for every relevant stimulus.
The radius `D` is positive; the threshold interval has length `D`.
Remark 1 concerns `0 < D < min (1/2) ‖x‖`. The extension to arbitrary `x` and `D > 0`,
including `x = 0` and `D = 1`, is derived here for cylinder volume only.
Sources: Tyukin et al., *High-Dimensional Brain*, Remark 1,
https://doi.org/10.1007/s11538-018-0415-5. -/
theorem parameterCylinder_volume_pos {n : ℕ} (x : V n) {D : ℝ} (hD : 0 < D) :
    0 < (volume.prod volume) (parameterCylinder x D) := by
  rw [parameterCylinder, Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_pos (measure_ball_pos volume _ hD).ne' (by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith)

private theorem stimulusLaw_closedBall (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (stimulusLaw n).real (closedBall 0 r) = r ^ n := by
  rw [stimulusLaw_real, inter_eq_right.mpr (closedBall_subset_closedBall hr'),
    Measure.addHaar_real_closedBall' volume (0 : V n) hr, finrank_euclideanSpace, Fintype.card_fin]
  exact mul_div_cancel_right₀ _ (ENNReal.toReal_pos
    (measure_closedBall_pos volume (0 : V n) one_pos).ne' measure_closedBall_lt_top.ne).ne'

/-- The joint probability of detecting the relevant stimulus `x` and rejecting all backgrounds
is at least the supremum over `0 < ε < 1 - 2D` of the shell
probability `1 - (1 - ε)^n` times the bound `(1 - ρ^(n/2)/2)^M`, where
`ρ = 1 - ((1 - ε - 2D)/(1 + D))²`. No maximizer in the open interval is required.
The perturbation radius `D` is positive.
The radius is strictly less than `1/2`.
The relevant stimulus is uniform in the closed unit ball in dimension `n`.
The `M` background stimuli are independent draws from the same law, also independent of `x`.
The weights are a measurable function of `x` alone.
The threshold is a measurable function of `x` alone.
Whenever `D < ‖x‖ ≤ 1`, the chosen weights and threshold belong to `parameterCylinder x D`.
This is the per-selector interpretation of (17): the probability is taken for each fixed
measurable choice of parameters, not for the event that all choices succeed simultaneously.
Sources: Tyukin et al., *High-Dimensional Brain*, Theorem 1(2), (16)–(17) and Appendix B,
https://doi.org/10.1007/s11538-018-0415-5. The supremum bound for each such selector is derived
here from the shell estimate for each admissible ε. -/
theorem robust_selectivity_probability_ge {n : ℕ} (M : ℕ) {D : ℝ} (hD : 0 < D) (hD' : D < 1 / 2)
    (w : V n → V n) (θ : V n → ℝ) (hw : Measurable w) (hθ : Measurable θ)
    (hchoice : ∀ x, D < ‖x‖ → ‖x‖ ≤ 1 → (w x, θ x) ∈ parameterCylinder x D) :
    sSup ((fun ε : ℝ => (1 - (1 - ε) ^ n) *
      (1 - (1 - ((1 - ε - 2 * D) / (1 + D)) ^ 2) ^ ((n : ℝ) / 2) / 2) ^ M) ''
      Ioo 0 (1 - 2 * D)) ≤
      ((stimulusLaw n).prod (Measure.pi fun _ : Fin M => stimulusLaw n)).real
        {p | θ p.1 < ⟪w p.1, p.1⟫_ℝ ∧ ∀ i, ⟪w p.1, p.2 i⟫_ℝ ≤ θ p.1} := by
  classical
  let μ := stimulusLaw n
  let ν := Measure.pi fun _ : Fin M => stimulusLaw n
  let A : Set (V n × (Fin M → V n)) :=
    {p | θ p.1 < ⟪w p.1, p.1⟫_ℝ ∧ ∀ i, ⟪w p.1, p.2 i⟫_ℝ ≤ θ p.1}
  have hbg (i : Fin M) : MeasurableSet
      {p : V n × (Fin M → V n) | ⟪w p.1, p.2 i⟫_ℝ ≤ θ p.1} :=
    measurableSet_le ((hw.comp measurable_fst).inner ((measurable_pi_apply i).comp measurable_snd))
      (hθ.comp measurable_fst)
  have hm : MeasurableSet A := by
    change MeasurableSet ({p : V n × (Fin M → V n) | θ p.1 < ⟪w p.1, p.1⟫_ℝ} ∩
      {p : V n × (Fin M → V n) | ∀ i, ⟪w p.1, p.2 i⟫_ℝ ≤ θ p.1})
    apply MeasurableSet.inter
    · exact measurableSet_lt (hθ.comp measurable_fst)
        ((hw.comp measurable_fst).inner measurable_fst)
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter hbg
  apply csSup_le ((Set.nonempty_Ioo.mpr (by linarith : 0 < 1 - 2 * D)).image _)
  rintro _ ⟨ε, ⟨hε, hε'⟩, rfl⟩
  let h := (1 - ε - 2 * D) / (1 + D)
  have hnum : 0 < 1 - ε - 2 * D := by linarith
  have hden : 0 < 1 + D := by positivity
  have hh : 0 ≤ h := (div_pos hnum hden).le
  have hh' : h ≤ 1 := (div_le_one hden).mpr (by linarith)
  let b := (1 - (1 - h ^ 2) ^ ((n : ℝ) / 2) / 2) ^ M
  let S := closedBall (0 : V n) 1 \ closedBall 0 (1 - ε)
  have hS : MeasurableSet S := measurableSet_closedBall.diff measurableSet_closedBall
  have hrad : 1 - ε ≤ 1 := by linarith
  have hmass : μ.real S = 1 - (1 - ε) ^ n := by
    rw [show μ.real S = _ from measureReal_sdiff (closedBall_subset_closedBall hrad)
      measurableSet_closedBall (measure_ne_top μ _)]
    simp only [μ, stimulusLaw_closedBall n zero_le_one le_rfl, one_pow,
      stimulusLaw_closedBall n (by linarith : 0 ≤ 1 - ε) hrad]
  have hfib (x : V n) (hx : x ∈ S) : b ≤ ν.real (Prod.mk x ⁻¹' A) := by
    have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hx2 : 1 - ε < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    have hxD : D < ‖x‖ := by linarith
    have hp := hchoice x hxD hx1
    have htarget := detects_of_mem_parameterCylinder hx1 hD hxD hp
    have hw1 := norm_lt_of_mem_ball hp.1
    change ‖w x‖ < ‖normalize x‖ + D at hw1
    rw [norm_normalize (norm_pos_iff.mp (hD.trans hxD))] at hw1
    have hth := hp.2.1
    change ‖x‖ - 2 * D ≤ θ x at hth
    have hcut : h * ‖w x‖ ≤ θ x := calc
      _ ≤ h * (1 + D) := mul_le_mul_of_nonneg_left hw1.le hh
      _ = 1 - ε - 2 * D := div_mul_cancel₀ _ hden.ne'
      _ ≤ _ := by linarith
    have hw0 : w x ≠ 0 := by
      intro hz
      rw [hz, inner_zero_left] at htarget
      linarith
    change b ≤ ν.real {xs | θ x < ⟪w x, x⟫_ℝ ∧ ∀ i, ⟪w x, xs i⟫_ℝ ≤ θ x}
    simp only [htarget, true_and]
    exact silent_probability M (w x) hw0 hh hh' hcut
  have hbound : ENNReal.ofReal b * μ S ≤ μ.prod ν A := by
    rw [← lintegral_indicator_const hS, Measure.prod_apply hm]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact (ENNReal.ofReal_le_ofReal (hfib x hx)).trans_eq
        (ofReal_measureReal (measure_ne_top ν _))
    · simp [hx]
  have hr := ENNReal.toReal_mono (measure_ne_top (μ.prod ν) A) hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by
    have hhpow := Real.rpow_le_one (show 0 ≤ 1 - h ^ 2 by
      nlinarith [mul_nonneg (sub_nonneg.mpr hh') (by linarith : 0 ≤ 1 + h)])
      (by linarith [sq_nonneg h] : 1 - h ^ 2 ≤ 1) (show 0 ≤ (n : ℝ) / 2 by positivity)
    exact pow_nonneg (by linarith) M)] at hr
  change b * μ.real S ≤ (μ.prod ν).real A at hr
  rw [hmass, mul_comm] at hr
  exact hr

private theorem reliability_of_count_le {z φ : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hφ : 0 < φ) {M : ℕ} (hM : (M : ℝ) ≤ -Real.log φ * ((1 - z) / z)) :
    φ ≤ (1 - z) ^ M := by
  have h1 : 0 < 1 - z := sub_pos.mpr hz'
  have hl : -(z / (1 - z)) ≤ Real.log (1 - z) := by
    calc
      _ = 1 - (1 - z)⁻¹ := by field_simp; ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos h1
  have hc : (M : ℝ) * z ≤ -Real.log φ * (1 - z) := by
    rw [← mul_div_assoc] at hM
    exact (le_div_iff₀ hz).mp hM
  apply (Real.log_le_log_iff hφ (pow_pos h1 _)).mp
  rw [Real.log_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg M))
  rw [mul_neg, ← mul_div_assoc]
  linarith [(div_le_iff₀ h1).2 hc]

/-- Write `α = log (‖w‖ / sqrt (‖w‖² - θ²))`. Then `α > 0`, and for every natural number of
background stimuli up to `floor (-log φ * (2 exp (α n) - 1))`, the bound (15) is at least `φ`.
The threshold `θ` is positive.
The threshold is strictly below the weight norm `‖w‖`.
The desired reliability `φ` is positive.
The reliability is strictly below one.
Sources: Tyukin et al., *High-Dimensional Brain*, Corollary 1, (18) and Appendix C, (34)–(35),
https://doi.org/10.1007/s11538-018-0415-5. -/
theorem capacity_lower_bound {n : ℕ} (w : V n) {θ φ : ℝ} (hθ : 0 < θ) (hw : θ < ‖w‖)
    (hφ : 0 < φ) (hφ' : φ < 1) :
    let α := Real.log (‖w‖ / Real.sqrt (‖w‖ ^ 2 - θ ^ 2))
    0 < α ∧ ∀ M : ℕ, M ≤ ⌊-Real.log φ * (2 * Real.exp (α * n) - 1)⌋₊ →
      φ ≤ (1 - (1 - (θ / ‖w‖) ^ 2) ^ ((n : ℝ) / 2) / 2) ^ M := by
  let r := Real.sqrt (‖w‖ ^ 2 - θ ^ 2)
  have hw' := hθ.trans hw
  have hs : 0 < ‖w‖ ^ 2 - θ ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hw) (add_pos hw' hθ)]
  have hr : 0 < r := Real.sqrt_pos.2 hs
  have hrw : r < ‖w‖ := by
    apply (Real.sqrt_lt hs.le hw'.le).2
    nlinarith [sq_pos_of_pos hθ]
  have hα := Real.log_pos ((one_lt_div hr).2 hrw)
  refine ⟨hα, fun M hM => ?_⟩
  let q := r / ‖w‖
  have hq : 0 < q := div_pos hr hw'
  have hq' : q ≤ 1 := (div_le_one hw').2 hrw.le
  have hfrac : 1 - (θ / ‖w‖) ^ 2 = (‖w‖ ^ 2 - θ ^ 2) / ‖w‖ ^ 2 := by
    field_simp
  have hpow : (1 - (θ / ‖w‖) ^ 2) ^ ((n : ℝ) / 2) = q ^ n := by
    rw [hfrac, Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_natCast,
      Real.sqrt_div hs.le, Real.sqrt_sq hw'.le]
  have hexp : Real.exp (Real.log (‖w‖ / r) * n) = (q ^ n)⁻¹ := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (div_pos hw' hr), ← inv_pow]
    simp [q]
  change M ≤ ⌊-Real.log φ * (2 * Real.exp (Real.log (‖w‖ / r) * n) - 1)⌋₊ at hM
  rw [hexp] at hM
  have hp := pow_pos hq n
  have hp' := pow_le_one₀ hq.le hq' (n := n)
  have hcoef : 2 * (q ^ n)⁻¹ - 1 = (1 - q ^ n / 2) / (q ^ n / 2) := by
    field_simp
  rw [hcoef] at hM
  have hM' := (Nat.cast_le.mpr hM : (M : ℝ) ≤ _).trans (Nat.floor_le (by
    apply mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hφ.le hφ'.le))
    exact div_nonneg (by linarith) (by positivity)))
  rw [hpow]
  exact reliability_of_count_le (by positivity) (by linarith) hφ hM'

end ThresholdNeuron
