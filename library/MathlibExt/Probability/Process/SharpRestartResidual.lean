/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Queueing.EquilibriumResidualMeasure
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import MathlibExt.Probability.Distributions.ExponentialMemoryless
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residual-lifetime crossings for deterministic restart

A trial that finishes exactly at the timer succeeds. Cost per trial is the truncated
completion time. Negative and positive signs of the difference between the original and
residual survival curves diagnose beneficial and detrimental timers, respectively.

Eliazar and Reuveni, *Mean-performance of sharp restart I: Statistical roadmap*,
§§2–4.1, give the residual ratio and signed area for a positive input density. Here
right-continuity handles atoms, and extended means include timers with no chance of success.
-/

noncomputable section

namespace ProbabilityTheory.SharpRestart

open MeasureTheory Filter Set Real
open scoped Topology ENNReal

private abbrev avg (μ : Measure ℝ) := ∫ x, x ∂μ
private abbrev cap (μ : Measure ℝ) (t : ℝ) := ∫ x, min x t ∂μ
private abbrev tail (μ : Measure ℝ) (t : ℝ) := μ.real (Ioi t)
local notation "ρ" => equilibriumResidualMeasure

/-- **Mean at a deterministic restart timer.** For a probability law of a nonnegative duration
$T$ and a positive timer $t$, the per-attempt mean cost is $E[\min(T,t)]$ and the success
probability is $P(T\le t)$. Their ratio is the mean time under independent repeated attempts.
Positive cost and zero success probability give an infinite mean.

Sources:
- A. Pal and S. Reuveni, [*First Passage Under Restart*, (1), (3), p. 2](https://arxiv.org/pdf/1607.06048#page=2), for the mean attempt-cost/success ratio with strict success before restart.
- I. Eliazar and S. Reuveni, [*Mean-performance of sharp restart I: Statistical roadmap*, §2, (1)–(2), pp. 3–4](https://arxiv.org/pdf/2003.14116v2#page=4), for the fixed timer with completion on ties. -/
@[expose] public def timerMean (μ : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ x, min x t ∂μ) / μ (Iic t)

/-- **Signed residual survival difference.** For a nonnegative input law with positive finite mean,
subtract the equilibrium residual survival probability at $t$ from the original one. Both use
strict tails, so a completion at $t$ is not counted as a restart.

Source: Eliazar and Reuveni,
[§3, (4), pp. 5–6](https://arxiv.org/pdf/2003.14116v2#page=6). -/
@[expose] public def survivalGap (μ : Measure ℝ) (t : ℝ) : ℝ :=
  μ.real (Ioi t) - (equilibriumResidualMeasure μ).real (Ioi t)

private lemma ae_nonneg_of_measure_Iio_eq_zero {μ : Measure ℝ} (hs : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff]
  simpa only [not_le, Iio] using hs

private lemma measurable_strictTail (μ : Measure ℝ) : Measurable fun t : ℝ ↦ μ (Ioi t) := by
  have h : Antitone fun t : ℝ ↦ μ (Ioi t) := fun _ _ hab ↦ measure_mono (Ioi_subset_Ioi hab)
  exact h.measurable

private lemma extmean {μ : Measure ℝ} (hs : μ (Iio 0) = 0) (hi : Integrable (fun x : ℝ ↦ x) μ) :
    ∫⁻ x, ENNReal.ofReal x ∂μ = ENNReal.ofReal (avg μ) :=
  (ofReal_integral_eq_lintegral_ofReal hi (ae_nonneg_of_measure_Iio_eq_zero hs)).symm

private lemma rprob {μ : Measure ℝ} (hs : μ (Iio 0) = 0) (hi : Integrable (fun x : ℝ ↦ x) μ)
    (hp : 0 < avg μ) : IsProbabilityMeasure (ρ μ) := by
  exact ⟨equilibriumResidualMeasure_univ hs (by rw [extmean hs hi]; positivity)
    (by rw [extmean hs hi]; exact ENNReal.ofReal_lt_top)⟩

private lemma rside (μ : Measure ℝ) : ρ μ (Iio 0) = 0 := by
  rw [equilibriumResidualMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, show Iio (0 : ℝ) ∩ Ici 0 = ∅ by ext; simp]
  simp

private lemma tail_int {μ : Measure ℝ} (hs : μ (Iio 0) = 0) (hi : Integrable (fun x : ℝ ↦ x) μ) :
    IntegrableOn (tail μ) (Ioi 0) := by
  apply integrable_toReal_of_lintegral_ne_top (measurable_strictTail μ).aemeasurable
  change (∫⁻ t in Ioi (0 : ℝ), μ {a : ℝ | t < a}) ≠ ∞
  rw [← lintegral_eq_lintegral_meas_lt μ (ae_nonneg_of_measure_Iio_eq_zero hs)
    measurable_id.aemeasurable, extmean hs hi]
  exact ENNReal.ofReal_ne_top

private lemma cap_int {μ : Measure ℝ} [IsFiniteMeasure μ] (hs : μ (Iio 0) = 0)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun x : ℝ ↦ min x t) μ :=
  (integrable_const t).mono' (by fun_prop) ((ae_nonneg_of_measure_Iio_eq_zero hs).mono fun x hx ↦ by
    rw [Real.norm_of_nonneg (le_min hx ht)]; exact min_le_right _ _)

/-- **Time spent on independent attempts.** Attempt $j$ costs $\min(T_j,t)$ if every earlier
attempt exceeded the timer and costs zero otherwise. For nonnegative durations and $t>0$, this sum
is the time until completion: if all attempts fail, each costs $t$ and the sum is infinite.
At $t=0$ there is no such interpretation: retries can cost zero forever.

Source: Eliazar and Reuveni,
[§2, sharp-restart algorithm, p. 3](https://arxiv.org/pdf/2003.14116v2#page=3),
for positive durations and timers; here the durations may include zero. -/
@[expose] public def elapsed {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (min (X j ω) t) *
    ∏ i ∈ Finset.range j, (Ioi t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (X i ω)

/-- **Mean of the repeated-attempt completion time.** For iid nonnegative completion
times, the expected elapsed time at a positive timer equals the truncated
one-attempt mean divided by the probability of completion by that timer, even if the
expected elapsed time is infinite.

Source: Eliazar and Reuveni, [§2, (1)–(2), p. 4](https://arxiv.org/pdf/2003.14116v2#page=4).
The sum of charged attempts covers atoms and zero success probability. -/
public theorem lintegral_elapsed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Iio 0) = 0)
    (X : ℕ → Ω → ℝ) (ind : iIndepFun X P) (law : ∀ i, MeasurePreserving (X i) P μ)
    {t : ℝ} (ht : 0 < t) : (∫⁻ ω, elapsed X t ω ∂P) = timerMean μ t := by
  classical
  let fail := (Ioi t).indicator (fun _ ↦ (1 : ℝ≥0∞))
  let cost (x : ℝ) := ENNReal.ofReal (min x t)
  have mf : Measurable fail := measurable_const.indicator measurableSet_Ioi
  have mc : Measurable cost := by dsimp [cost]; fun_prop
  have fc : ∫⁻ x, fail x ∂μ = μ (Ioi t) := by simp [fail, lintegral_indicator measurableSet_Ioi]
  have cc : ∫⁻ x, cost x ∂μ = ENNReal.ofReal (cap μ t) :=
    (ofReal_integral_eq_lintegral_ofReal (cap_int hs ht.le)
      ((ae_nonneg_of_measure_Iio_eq_zero hs).mono fun _ hx ↦ le_min hx ht.le)).symm
  let charge (j : ℕ) ω := cost (X j ω) * ∏ i ∈ Finset.range j, fail (X i ω)
  have meas j : Measurable (charge j) := (mc.comp (law j).measurable).mul
    (Finset.measurable_prod _ (fun i _ ↦ mf.comp (law i).measurable))
  have each j : (∫⁻ ω, charge j ω ∂P) = ENNReal.ofReal (cap μ t) * μ (Ioi t) ^ j := by
    let f (i : ℕ) := if i = j then cost else fail
    have F i : Measurable (f i) := by dsimp [f]; split <;> assumption
    have prod (ω) : charge j ω = ∏ i ∈ Finset.range (j + 1), f i (X i ω) := by
      dsimp only [charge]
      rw [Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range j, f i (X i ω))]
      simp only [f, ite_true]
      congr 1; apply Finset.prod_congr rfl; intro i hi
      rw [ite_eq_right (Finset.mem_range.mp hi).ne]
    have factor := lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range (j + 1))
      (fun i ↦ f i ∘ X i) (ind.comp f F) (fun i ↦ (F i).comp (law i).measurable)
    simp only [Function.comp_apply] at factor
    simp_rw [prod]; rw [factor, Finset.prod_range_succ]; simp_rw [(law _).lintegral_comp (F _)]
    rw [show f j = cost from ite_eq_left rfl, cc, mul_comm]; congr 1
    calc (∏ i ∈ Finset.range j, ∫⁻ x, f i x ∂μ) = ∏ _i ∈ Finset.range j, μ (Ioi t) := by
           apply Finset.prod_congr rfl; intro i h
           rw [show f i = fail from ite_eq_right (Finset.mem_range.mp h).ne, fc]
         _ = _ := by simp
  change (∫⁻ ω, ∑' j, charge j ω ∂P) = _
  rw [lintegral_tsum (fun j ↦ (meas j).aemeasurable)]; simp_rw [each]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ← prob_compl_eq_one_sub measurableSet_Ioi, compl_Ioi]; rfl

private lemma cap_interval (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Iio 0) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    cap μ t = ∫ s in 0..t, tail μ s := by
  have I : Integrable (fun x : ℝ ↦ min x t) μ := cap_int hs ht
  unfold cap
  rw [I.integral_eq_integral_meas_lt
      ((ae_nonneg_of_measure_Iio_eq_zero hs).mono fun _ hx ↦ le_min hx ht),
    intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  have e (s : ℝ) : μ.real {x : ℝ | s < min x t} = (Iio t).indicator (tail μ) s := by
    by_cases h : s < t <;> simp [lt_min_iff, h, tail, Ioi]
  simp_rw [e]
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  congr 2; ext; simp [and_comm]

private lemma rcdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Iio 0) = 0)
    (hi : Integrable (fun x : ℝ ↦ x) μ) (hp : 0 < avg μ) {t : ℝ} (ht : 0 ≤ t) :
    (ρ μ).real (Iic t) = (∫ s in 0..t, tail μ s) / avg μ := by
  have hm : Measurable (fun s : ℝ ↦ μ (Ioi s) / ENNReal.ofReal (avg μ)) :=
    (measurable_strictTail μ).div_const _
  rw [measureReal_def, equilibriumResidualMeasure_eq_withDensity, extmean hs hi,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    ← integral_toReal hm.aemeasurable (.of_forall fun s ↦
      ENNReal.div_lt_top (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hp).ne'),
    intervalIntegral.integral_of_le ht]
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofReal hp.le, ← measureReal_def]
  rw [← integral_div]; congr 1
  rw [inter_comm, Ici_inter_Iic, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]

/-- **Mean restart time from the residual distribution function.** For a nonnegative input with
positive finite mean $m$, then at a positive timer $t$ its restarted mean is
$m F_{\mathrm{res}}(t)/F(t)$. The ratio is taken in extended nonnegative reals, and
so includes timers with zero completion probability.

Source: Eliazar and Reuveni, [§3, (4), pp. 5–6](https://arxiv.org/pdf/2003.14116v2#page=6),
for inputs with positive density. The identity here permits atoms and gaps in the support. -/
public theorem timerMean_eq_residual_ratio (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : μ (Iio 0) = 0) (hi : Integrable (fun x : ℝ ↦ x) μ) (hp : 0 < ∫ x, x ∂μ)
    {t : ℝ} (ht : 0 < t) : timerMean μ t =
      ENNReal.ofReal (∫ x, x ∂μ) * equilibriumResidualMeasure μ (Iic t) / μ (Iic t) := by
  have := rprob hs hi hp
  rw [timerMean]; congr 1
  have e := rcdf μ hs hi hp ht.le
  rw [← cap_interval μ hs ht.le, eq_div_iff hp.ne'] at e
  have P : (ρ μ) (Iic t) = ENNReal.ofReal ((ρ μ).real (Iic t)) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [show equilibriumResidualMeasure μ (Iic t) = _ from P,
    ← ENNReal.ofReal_mul hp.le, mul_comm]; exact congrArg ENNReal.ofReal e.symm

private lemma cap_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (hs : μ (Iio 0) = 0)
    (hp : 0 < avg μ) {t : ℝ} (ht : 0 < t) : 0 < cap μ t := by
  have I : Integrable (fun x : ℝ ↦ min x t) μ := cap_int hs ht.le
  have nn : 0 ≤ᵐ[μ] (fun x : ℝ ↦ min x t) :=
    (ae_nonneg_of_measure_Iio_eq_zero hs).mono fun _ hx ↦ le_min hx ht.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae nn) fun e ↦ ?_
  have z := (integral_eq_zero_iff_of_nonneg_ae nn I).mp e.symm
  have allz : (fun x : ℝ ↦ x) =ᵐ[μ] 0 := by
    filter_upwards [z] with x hx; change min x t = 0 at hx; change x = 0
    rcases le_total x t with h | h
    · rwa [min_eq_left h] at hx
    · rw [min_eq_right h] at hx; linarith
  exact hp.ne' (by simpa using integral_congr_ae allz)

private lemma centered (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Iio 0) = 0)
    (hi : Integrable (fun x : ℝ ↦ x) μ) (hp : 0 < avg μ) {t : ℝ} (ht : 0 ≤ t) :
    cap μ t - avg μ * μ.real (Iic t) = avg μ * survivalGap μ t := by
  have := rprob hs hi hp
  have C := rcdf μ hs hi hp ht
  rw [← cap_interval μ hs ht, eq_div_iff hp.ne'] at C
  simp only [survivalGap, survival_eq_one_sub_cdf, cdf_eq_real]; linarith

/-- **Residual criterion at a timer.** For a nonnegative completion time of positive finite
mean, restarting at $t>0$ helps exactly when the original strict tail is smaller than the
residual tail, and hurts exactly when it is larger. A tie counts as success, and a timer
with zero success probability has infinite mean rather than zero.

Source: Eliazar and Reuveni, [§3, (4), pp. 5–6](https://arxiv.org/pdf/2003.14116v2#page=6).
The extended-mean convention also covers timers below the support and laws with atoms. -/
public theorem timerMean_compare (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Iio 0) = 0)
    (hi : Integrable (fun x : ℝ ↦ x) μ) (hp : 0 < ∫ x, x ∂μ) {t : ℝ} (ht : 0 < t) :
    (timerMean μ t < ENNReal.ofReal (∫ x, x ∂μ) ↔ survivalGap μ t < 0) ∧
      (ENNReal.ofReal (∫ x, x ∂μ) < timerMean μ t ↔ 0 < survivalGap μ t) := by
  have H := centered μ hs hi hp ht.le
  have cost := cap_pos hs hp ht
  by_cases z : μ (Iic t) = 0
  · have p : μ.real (Iic t) = 0 := by simp [measureReal_def, z]
    have g : 0 < survivalGap μ t := by
      rw [p, mul_zero, sub_zero] at H; exact pos_of_mul_pos_right (H ▸ cost) hp.le
    simp [timerMean, z, ENNReal.div_zero (ENNReal.ofReal_pos.mpr cost).ne', g, g.not_gt]
  · have q : 0 < μ.real (Iic t) := ENNReal.toReal_pos z (measure_ne_top _ _)
    have e : timerMean μ t = ENNReal.ofReal (cap μ t / μ.real (Iic t)) := by
      rw [timerMean, ENNReal.ofReal_div_of_pos q, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [e, ENNReal.ofReal_lt_ofReal_iff hp, ENNReal.ofReal_lt_ofReal_iff (div_pos cost q),
      div_lt_iff₀ q, lt_div_iff₀ q]
    change (cap μ t < avg μ * μ.real (Iic t) ↔ _) ∧ (avg μ * μ.real (Iic t) < cap μ t ↔ _)
    constructor
    · rw [← sub_neg, H, ← mul_zero (avg μ), mul_lt_mul_iff_right₀ hp, mul_zero]
    · rw [← sub_pos, H, ← mul_zero (avg μ), mul_lt_mul_iff_right₀ hp, mul_zero]

private lemma residual_first {μ : Measure ℝ} [IsProbabilityMeasure μ] (hs : μ (Iio 0) = 0)
    (h2 : MemLp (fun x : ℝ ↦ x) 2 μ) (hp : 0 < avg μ) :
    Integrable (fun x : ℝ ↦ x) (ρ μ) ∧
      avg (ρ μ) = (∫ x, x ^ 2 ∂μ) / (2 * avg μ) := by
  have hi := h2.integrable one_le_two
  have si : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    (memLp_two_iff_integrable_sq h2.aestronglyMeasurable).mp h2
  have mom := lintegral_pow_equilibriumResidualMeasure hs
    (by rw [extmean hs hi]; positivity) (by rw [extmean hs hi]; exact ENNReal.ofReal_lt_top) 1
  have nn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg x
  have M : ∫⁻ x, ENNReal.ofReal x ∂ρ μ = ENNReal.ofReal ((∫ x, x ^ 2 ∂μ) / (2 * avg μ)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ofReal_integral_eq_lintegral_ofReal si (.of_forall fun x ↦ sq_nonneg x), ← extmean hs hi]
    simpa using mom
  have ri : Integrable (fun x : ℝ ↦ x) (ρ μ) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_nonneg_of_measure_Iio_eq_zero (rside μ))).mp (M ▸ ENNReal.ofReal_ne_top)
  refine ⟨ri, ?_⟩; rw [extmean (rside μ) ri] at M
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg_of_ae (ae_nonneg_of_measure_Iio_eq_zero (rside μ)))
    (div_nonneg nn (by positivity))).mp M

/-- **Signed area between survival curves.** For a nonnegative completion time with
positive mean $m$ and finite second moment, the original survival curve minus its
equilibrium residual survival curve is integrable over positive timers, with integral
$(m^2-\operatorname{Var}(T))/(2m)$.

Source: Eliazar and Reuveni, [§4.1, (5), p. 7](https://arxiv.org/pdf/2003.14116v2#page=7).
The formula here does not require an input density. -/
public theorem signed_area (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Iio 0) = 0)
    (h2 : MemLp (fun x : ℝ ↦ x) 2 μ) (hp : 0 < ∫ x, x ∂μ) :
    let m := ∫ x, x ∂μ
    IntegrableOn (survivalGap μ) (Ioi 0) ∧
      (∫ t in Ioi 0, survivalGap μ t) = (m ^ 2 - variance (fun x : ℝ ↦ x) μ) / (2 * m) := by
  obtain ⟨ri, rm⟩ := residual_first hs h2 hp
  have hi := h2.integrable one_le_two
  have a := tail_int hs hi
  have b := tail_int (rside μ) ri
  refine ⟨a.sub b, ?_⟩
  have mean (ν : Measure ℝ) (s : ν (Iio 0) = 0) (h : Integrable (fun x : ℝ ↦ x) ν) :
      (∫ t in Ioi 0, tail ν t) = avg ν :=
      (h.integral_eq_integral_meas_lt (ae_nonneg_of_measure_Iio_eq_zero s)).symm
  change (∫ t in Ioi 0, tail μ t - tail (ρ μ) t) = _
  rw [integral_sub a b, mean μ hs hi, mean _ (rside μ) ri, rm, variance_eq_sub h2]
  change avg μ - (∫ x, x ^ 2 ∂μ) / (2 * avg μ) =
    (avg μ ^ 2 - ((∫ x, x ^ 2 ∂μ) - avg μ ^ 2)) / (2 * avg μ)
  field_simp [hp.ne']; ring

private lemma signs {f : ℝ → ℝ} :
    ((∫ x in Ioi 0, f x) < 0 → ∃ x > 0, f x < 0) ∧
      (0 < (∫ x in Ioi 0, f x) → ∃ x > 0, 0 < f x) := by
  constructor <;> intro H <;> by_contra! opposite
  · exact H.not_ge (setIntegral_nonneg measurableSet_Ioi opposite)
  · exact H.not_ge (setIntegral_nonpos measurableSet_Ioi opposite)

/-- **Timers detected by the coefficient of variation.** For a nonnegative duration of positive
mean and finite second moment, variance above the squared mean implies that some positive
deterministic timer improves the mean. If the variance is below the squared mean,
some positive deterministic timer worsens it. These are existence criteria, not assertions
about all timers or about Poisson restart.

Source: Eliazar and Reuveni,
[§4.1, (5) and the two existence criteria, p. 7](https://arxiv.org/pdf/2003.14116v2#page=7). -/
public theorem exists_timer_of_variance (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : μ (Iio 0) = 0) (h2 : MemLp (fun x : ℝ ↦ x) 2 μ) (hp : 0 < ∫ x, x ∂μ) :
    let m := ∫ x, x ∂μ
    (m ^ 2 < variance (fun x : ℝ ↦ x) μ → ∃ t > 0, timerMean μ t < ENNReal.ofReal m) ∧
      (variance (fun x : ℝ ↦ x) μ < m ^ 2 → ∃ t > 0, ENNReal.ofReal m < timerMean μ t) := by
  have A := (signed_area μ hs h2 hp).2
  have cmp := fun {t : ℝ} (ht : 0 < t) ↦ timerMean_compare μ hs (h2.integrable one_le_two) hp ht
  constructor <;> intro h
  · obtain ⟨t, ht, g⟩ := (signs (f := survivalGap μ)).1 (by
      rw [A]; exact div_neg_of_neg_of_pos (sub_neg.mpr h) (by positivity))
    exact ⟨t, ht, (cmp ht).1.mpr g⟩
  · obtain ⟨t, ht, g⟩ := (signs (f := survivalGap μ)).2 (by
      rw [A]; exact div_pos (sub_pos.mpr h) (by positivity))
    exact ⟨t, ht, (cmp ht).2.mpr g⟩

private lemma right_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    ContinuousWithinAt (tail μ) (Ici s) s := by
  have e : tail μ = fun t ↦ 1 - cdf μ t := funext (survival_eq_one_sub_cdf μ)
  rw [e]; exact continuousWithinAt_const.sub ((cdf μ).right_continuous s)

-- Right continuity recovers the values at atoms (and at the origin) from almost-everywhere data.
private lemma right_zero {f : ℝ → ℝ} (right : ∀ x, ContinuousWithinAt f (Ici x) x)
    (ae : f =ᵐ[volume.restrict (Ioi 0)] 0) {t : ℝ} (ht : 0 ≤ t) : f t = 0 := by
  have D : Dense {x : ℝ | 0 < x → f x = 0} :=
    Measure.dense_of_ae (μ := volume) (ae_imp_of_ae_restrict ae)
  by_contra ne
  have U : {x : ℝ | f x ≠ 0} ∈ 𝓝[≥] t := (right t).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds ne)
  obtain ⟨b, hb, sub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp U
  obtain ⟨x, hx, mem⟩ := D.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hb)
  exact (sub ⟨mem.1.le, mem.2⟩) (hx (ht.trans_lt mem.1))

private lemma rigid (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Iio 0) = 0)
    (hi : Integrable (fun x : ℝ ↦ x) μ) (hp : 0 < avg μ) (zero : ∀ t ≥ 0, survivalGap μ t = 0) :
    μ = expMeasure (avg μ)⁻¹ := by
  have := rprob hs hi hp
  let m := avg μ
  let F (t : ℝ) := ∫ s in 0..t, tail μ s
  let G (t : ℝ) := 1 - F t / m
  have equal (t : ℝ) (ht : 0 ≤ t) : tail μ t = G t := by
    have e : tail μ t = tail (ρ μ) t := sub_eq_zero.mp (zero t ht)
    rw [e, tail, survival_eq_one_sub_cdf, cdf_eq_real, rcdf μ hs hi hp ht]
  have anti : Antitone (tail μ) := fun x y h ↦ measureReal_mono (Ioi_subset_Ioi h)
  have FC : Continuous F :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ anti.intervalIntegrable) 0
  have GC : Continuous G := continuous_const.sub (FC.div_const m)
  have dF (t : ℝ) : HasDerivWithinAt F (tail μ t) (Ici t) t :=
    intervalIntegral.integral_hasDerivWithinAt_right (anti.intervalIntegrable)
      (measurable_strictTail μ).ennreal_toReal.stronglyMeasurable.stronglyMeasurableAtFilter
      ((right_tail μ t).mono Ioi_subset_Ici_self)
  let H (t : ℝ) := Real.exp (t / m) * G t
  have HC : Continuous H := (Real.continuous_exp.comp (continuous_id.div_const m)).mul GC
  have dH (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt H 0 (Ici t) t := by
    have dg : HasDerivWithinAt G (0 - tail μ t / m) (Ici t) t :=
      (hasDerivWithinAt_const ..).sub ((dF t).div_const m)
    have de := ((hasDerivAt_id t).div_const m).exp
    have dr := de.hasDerivWithinAt (s := Ici t) |>.mul dg
    dsimp only [id] at dr
    convert dr using 1; rw [equal t ht]; ring
  have sol (t : ℝ) (ht : 0 ≤ t) : tail μ t = Real.exp (-(t / m)) := by
    have h := constant_of_has_deriv_right_zero (a := 0) (b := t) HC.continuousOn
      (fun x hx ↦ dH x hx.1) t (right_mem_Icc.mpr ht)
    change Real.exp (t / m) * G t = Real.exp (0 / m) * (1 - (∫ s in (0 : ℝ)..0, tail μ s) / m) at h
    simp only [intervalIntegral.integral_same, zero_div, Real.exp_zero, sub_zero, one_mul] at h
    rw [equal t ht, Real.exp_neg, ← one_div, eq_div_iff (Real.exp_pos _).ne']; rwa [mul_comm]
  have r : 0 < m⁻¹ := inv_pos.mpr hp
  let _ := isProbabilityMeasure_expMeasure r
  apply Measure.eq_of_cdf; apply StieltjesFunction.ext; intro t; rw [cdf_expMeasure_eq r]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht]; have h := sol t ht
    rw [tail, survival_eq_one_sub_cdf, div_eq_mul_inv, mul_comm t] at h; linarith
  · rw [ite_eq_right ht, cdf_eq_real, measureReal_def,
      measure_mono_null (Iic_subset_Iio.mpr (lt_of_not_ge ht)) hs]; rfl

/-- **Universal neutrality characterizes exponential laws.** For a nonnegative law with
positive finite mean $m$, every positive deterministic timer gives the same mean $m$ if
and only if the input law is exponential of rate $1/m$.

Source: Eliazar and Reuveni, [§3, p. 6, after (4)](https://arxiv.org/pdf/2003.14116v2#page=6),
for the residual fixed-point observation. The criterion here also tests atomic inputs. -/
public theorem all_timers_neutral_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Iio 0) = 0)
    (hi : Integrable (fun x : ℝ ↦ x) μ) (hp : 0 < ∫ x, x ∂μ) :
    (∀ t > 0, timerMean μ t = ENNReal.ofReal (∫ x, x ∂μ)) ↔ μ = expMeasure (∫ x, x ∂μ)⁻¹ := by
  have := rprob hs hi hp
  have rc t := (right_tail μ t).sub (right_tail (ρ μ) t)
  constructor
  · intro neutral; apply rigid μ hs hi hp
    have z : survivalGap μ =ᵐ[volume.restrict (Ioi 0)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      obtain ⟨l, r⟩ := timerMean_compare μ hs hi hp ht
      rw [neutral t ht] at l r; simp only [lt_self_iff_false, false_iff] at l r
      exact le_antisymm (le_of_not_gt r) (le_of_not_gt l)
    exact fun t ht ↦ right_zero rc z ht
  · intro eq t ht
    have self : ρ μ = μ := (congrArg equilibriumResidualMeasure eq).trans
      ((equilibriumResidualMeasure_expMeasure (inv_pos.mpr hp)).trans eq.symm)
    have z : survivalGap μ t = 0 := sub_eq_zero.mpr
      (congrArg (fun ν : Measure ℝ ↦ ν.real (Ioi t)) self.symm)
    obtain ⟨l, r⟩ := timerMean_compare μ hs hi hp ht; rw [z] at l r
    exact le_antisymm (le_of_not_gt (fun h ↦ (lt_irrefl 0) (r.mp h)))
      (le_of_not_gt (fun h ↦ (lt_irrefl 0) (l.mp h)))

private theorem balanced_points (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Iio 0) = 0)
    (h2 : MemLp (fun x : ℝ ↦ x) 2 μ) (hp : 0 < ∫ x, x ∂μ)
    (bal : variance (fun x : ℝ ↦ x) μ = (∫ x, x ∂μ) ^ 2) (notExp : μ ≠ expMeasure (∫ x, x ∂μ)⁻¹) :
    (∃ t > 0, timerMean μ t < ENNReal.ofReal (∫ x, x ∂μ)) ∧
      ∃ t > 0, ENNReal.ofReal (∫ x, x ∂μ) < timerMean μ t := by
  have hi := h2.integrable one_le_two
  have := rprob hs hi hp
  obtain ⟨integ, area⟩ := signed_area μ hs h2 hp
  rw [bal, sub_self, zero_div] at area
  have notzero (z : survivalGap μ =ᵐ[volume.restrict (Ioi 0)] 0) : False :=
    notExp (rigid μ hs hi hp (fun t ht ↦ right_zero
      (fun s ↦ (right_tail μ s).sub (right_tail (ρ μ) s)) z ht))
  constructor
  · by_contra! none; apply notzero
    apply (integral_eq_zero_iff_of_nonneg_ae _ integ).mp area
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact le_of_not_gt (fun h ↦ (none t ht).not_gt ((timerMean_compare μ hs hi hp ht).1.mpr h))
  · by_contra! none; apply notzero
    have nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] -survivalGap μ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact neg_nonneg.mpr (le_of_not_gt fun h ↦
        (none t ht).not_gt ((timerMean_compare μ hs hi hp ht).2.mpr h))
    have he := (integral_eq_zero_iff_of_nonneg_ae nn integ.neg).mp (by
      simp only [Pi.neg_apply, integral_neg, area, neg_zero])
    filter_upwards [he] with t ht; exact neg_eq_zero.mp ht

/-- **Two intervals of opposite behavior at unit coefficient of variation.**
For a nonnegative duration of positive mean $m$ and variance $m^2$, suppose the law is not
exponential of rate $1/m$. A nonempty interval of positive timers gives mean below $m$, and
another nonempty interval gives mean above $m$.

Source: this borderline conclusion is deduced here from the residual criterion and signed
area of Eliazar and Reuveni,
[§§3–4.1, (4)–(5), pp. 6–7](https://arxiv.org/pdf/2003.14116v2#page=7). -/
public theorem balanced_crossings (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : μ (Iio 0) = 0)
    (h2 : MemLp (fun x : ℝ ↦ x) 2 μ) (hp : 0 < ∫ x, x ∂μ)
    (bal : variance (fun x : ℝ ↦ x) μ = (∫ x, x ∂μ) ^ 2) (notExp : μ ≠ expMeasure (∫ x, x ∂μ)⁻¹) :
    let m := ENNReal.ofReal (∫ x, x ∂μ)
    (∃ a > 0, ∃ b > a, ∀ t ∈ Ico a b, timerMean μ t < m) ∧
      (∃ c > 0, ∃ d > c, ∀ t ∈ Ico c d, m < timerMean μ t) := by
  have hi := h2.integrable one_le_two
  have := rprob hs hi hp
  have cmp := fun {t : ℝ} (h : 0 < t) ↦ timerMean_compare μ hs hi hp h
  have rc (t) : ContinuousWithinAt (survivalGap μ) (Ici t) t :=
    (right_tail μ t).sub (right_tail (ρ μ) t)
  obtain ⟨⟨a, ha, low⟩, ⟨c, hc, high⟩⟩ := balanced_points μ hs h2 hp bal notExp
  have neg := (rc a).preimage_mem_nhdsWithin (Iio_mem_nhds ((cmp ha).1.mp low))
  have pos := (rc c).preimage_mem_nhdsWithin (Ioi_mem_nhds ((cmp hc).2.mp high))
  obtain ⟨b, hb, below⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp neg
  obtain ⟨d, hd, above⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp pos
  exact ⟨⟨a, ha, b, hb, fun t h ↦ (cmp (ha.trans_le h.1)).1.mpr (below h)⟩,
    ⟨c, hc, d, hd, fun t h ↦ (cmp (hc.trans_le h.1)).2.mpr (above h)⟩⟩

end ProbabilityTheory.SharpRestart
