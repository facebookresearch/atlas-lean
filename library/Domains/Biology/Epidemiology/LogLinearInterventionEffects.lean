/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EulerLotka
public import MathlibExt.Probability.Distributions.GaussianCdf
public import MathlibExt.Probability.Median
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Log-linear model of intervention effects on the reproduction number

For countries `c`, days `t` and interventions `i`, with indicators `x_{i,t,c} ∈ {0, 1}` of the
active interventions, the reproduction number is

`R_{t,c} = R_{0,c} ∏ᵢ exp (-α_{i,c} x_{i,t,c})`, `α_{i,c} = αᵢ + z_{i,c}`,

where `R_{0,c} > 0` is the country's baseline, `αᵢ` the mean effect of intervention `i` and
`z_{i,c}` the country's deviation from it, with `z_{i,c} ∼ N(0, σᵢ²)` (partial pooling). The
*effectiveness* of an intervention with effect `α` is `e = 1 - exp (-α)`, the signed fractional
reduction of the reproduction number (negative for `α < 0`, when the intervention raises it).

Here `reproductionNumber R₀ α x` is the reproduction number of one country on one day, with
baseline `R₀`, the country's effects `α` and the indicators `x` (`true` for an active
intervention); `countryReproductionNumber` assembles `R_{t,c}` from the mean effects and the
country deviations.

Source: J. M. Brauner, S. Mindermann, M. Sharma et al., *Inferring the effectiveness of
government interventions against COVID-19*, Science 371 (2021) eabd9338, Materials and methods,
"Model": the product form of `R_{t,c}`, the partially pooled effects, the effectiveness
`1 - exp (-α)`, the remark on absolute effects (for a fixed effect, the magnitude of the change
of `R` is proportional to `R`), and the gamma generation interval. The bounds on the joint
effectiveness, the control threshold, the median and mean effectiveness and the growth-rate
formula are derived here; the growth rate uses the Euler–Lotka relation `R = (1 + r / b)^a`
for a gamma generation interval of shape `a` and rate `b`
(`MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber_gammaMeasure`).

## Main definitions

* `reproductionNumber`, `countryReproductionNumber`: the model's reproduction number.
* `effectiveness`, `jointEffectiveness`: the effectiveness of one intervention and of a set.
* `growthRate a b R = b (R^{1/a} - 1)`: for `a, b, R > 0`, the growth rate for a gamma generation
  interval.

## Main results

* `log_reproductionNumber`: `log R` is affine in the indicators, with intercept `log R₀`;
  `reproductionNumber_update_true`: changing intervention `i` from off to on multiplies `R`
  by `1 - eᵢ`, whatever `R₀` and the other interventions are, so the signed difference is `eᵢ R`
  (`reproductionNumber_sub_update_true`).
* `jointEffectiveness_eq`: `e_A = 1 - exp (-∑_{i ∈ A} αᵢ)`; for nonnegative effects,
  `effectiveness_le_jointEffectiveness` and `jointEffectiveness_le_sum` give `eᵢ ≤ e_A` for every
  `i ∈ A`, so `max_{i ∈ A} eᵢ ≤ e_A` for nonempty `A`, and `e_A ≤ ∑_{i ∈ A} eᵢ`.
* `reproductionNumber_lt_one_iff`: with the set `A` active, `R < 1` iff
  `∑_{i ∈ A} αᵢ > log R₀`.
* `isMedian_map_effectiveness_gaussianReal_iff`, `integral_effectiveness_gaussianReal`,
  `integral_effectiveness_gaussianReal_lt`: for an effect `α + z`, `z ∼ N(0, σ²)`, the median
  effectiveness is `1 - exp (-α)` and the mean is `1 - exp (-α + σ² / 2)`, smaller when `σ² > 0`
  (for `σ² = 0` the two agree, by `integral_effectiveness_gaussianReal`).
* `growthRate_spec`, `eq_growthRate`: for `a, b, R > 0`, `growthRate a b R` is the unique growth
  rate `r > -b` with Euler–Lotka reproduction number `R` for the gamma generation interval;
  `one_add_growthRate_div_update_true`: changing intervention `i` from off to on multiplies
  `1 + r / b` by `exp (-αᵢ / a)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal

namespace Domains.Biology.Epidemiology.LogLinearInterventionEffects

variable {ι : Type*}

/-- The **reproduction number of the log-linear model** for one country on one day:
`R₀ ∏ᵢ exp (-αᵢ xᵢ)`, with baseline `R₀`, effects `αᵢ` and indicators `xᵢ ∈ {0, 1}` of the active
interventions (`x i = true` when intervention `i` is active).

Source: Brauner et al. (2021), Materials and methods, "Model". -/
noncomputable def reproductionNumber [Fintype ι] (R₀ : ℝ) (α : ι → ℝ) (x : ι → Bool) : ℝ :=
  R₀ * ∏ i, exp (-α i * (if x i then 1 else 0))

/-- The model's **reproduction number `R_{t,c}`** for the country `c` on the day `t`: baseline
`R₀ c`, effects `αᵢ + zᵢ_c` (mean effect plus the country's deviation) and indicators
`x i t c`. In the source each deviation is drawn as `z_{i,c} ∼ N(0, σᵢ²)`.

Source: Brauner et al. (2021), Materials and methods, "Model". -/
noncomputable def countryReproductionNumber [Fintype ι] {C T : Type*} (R₀ : C → ℝ) (α : ι → ℝ)
    (z : ι → C → ℝ) (x : ι → T → C → Bool) (t : T) (c : C) : ℝ :=
  reproductionNumber (R₀ c) (fun i => α i + z i c) (fun i => x i t c)

/-- The **effectiveness** `1 - exp (-α)` of an intervention with effect `α`: the signed fractional
reduction of the reproduction number when it is switched on. It is negative for `α < 0`; for
`α = -log 2` the reproduction number doubles.

Source: Brauner et al. (2021), Materials and methods, "Model". -/
noncomputable def effectiveness (α : ℝ) : ℝ :=
  1 - exp (-α)

/-- The **joint effectiveness** `1 - ∏_{i ∈ A} (1 - eᵢ)` of a set `A` of interventions with
effects `αᵢ`.

Source: derived here from Brauner et al. (2021), Materials and methods, "Model". -/
noncomputable def jointEffectiveness (α : ι → ℝ) (A : Finset ι) : ℝ :=
  1 - ∏ i ∈ A, (1 - effectiveness (α i))

/-- For `a, b, R > 0`, the **growth rate** `b (R^{1/a} - 1)` of an epidemic with reproduction number
`R` and a gamma generation interval of shape `a` and rate `b` (see `growthRate_spec`).

Source: derived here from the Euler–Lotka relation for a gamma generation interval
(`MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber_gammaMeasure`); Brauner et al.
(2021) use the one-to-one correspondence between growth rate and reproduction number. -/
noncomputable def growthRate (a b R : ℝ) : ℝ :=
  b * (R ^ (1 / a) - 1)

theorem one_sub_effectiveness (α : ℝ) : 1 - effectiveness α = exp (-α) := by
  simp [effectiveness]

theorem effectiveness_lt_one (α : ℝ) : effectiveness α < 1 := by
  rw [effectiveness]
  linarith [exp_pos (-α)]

theorem reproductionNumber_eq [Fintype ι] (R₀ : ℝ) (α : ι → ℝ) (x : ι → Bool) :
    reproductionNumber R₀ α x = R₀ * exp (-∑ i, α i * (if x i then 1 else 0)) := by
  simp only [reproductionNumber, ← Real.exp_sum, neg_mul, Finset.sum_neg_distrib]

theorem reproductionNumber_pos [Fintype ι] {R₀ : ℝ} (hR₀ : 0 < R₀) (α : ι → ℝ) (x : ι → Bool) :
    0 < reproductionNumber R₀ α x := by
  rw [reproductionNumber_eq]
  positivity

/-- **Log-linearity.** For a baseline `R₀ > 0`, `log R = log R₀ - ∑ᵢ αᵢ xᵢ`.

Source: Brauner et al. (2021), Materials and methods, "Model". -/
theorem log_reproductionNumber [Fintype ι] {R₀ : ℝ} (hR₀ : 0 < R₀) (α : ι → ℝ) (x : ι → Bool) :
    log (reproductionNumber R₀ α x) = log R₀ - ∑ i, α i * (if x i then 1 else 0) := by
  rw [reproductionNumber_eq, log_mul hR₀.ne' (exp_pos _).ne', log_exp]
  ring

/-- **Switching on one intervention.** If intervention `i` is off, switching it on multiplies
the reproduction number by `1 - eᵢ`, whatever the baseline and the other interventions.

Source: Brauner et al. (2021), Materials and methods, "Model". -/
theorem reproductionNumber_update_true [Fintype ι] [DecidableEq ι] (R₀ : ℝ) (α : ι → ℝ)
    {x : ι → Bool} {i : ι} (hi : x i = false) :
    reproductionNumber R₀ α (Function.update x i true) =
      (1 - effectiveness (α i)) * reproductionNumber R₀ α x := by
  have hfun : (fun j => α j * (if Function.update x i true j then (1 : ℝ) else 0)) =
      Function.update (fun j => α j * (if x j then (1 : ℝ) else 0)) i (α i) := by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [Function.update_of_ne h]
  have hsum : ∑ j, α j * (if Function.update x i true j then (1 : ℝ) else 0) =
      α i + ∑ j, α j * (if x j then (1 : ℝ) else 0) := by
    rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
      ← Finset.add_sum_erase Finset.univ (fun j => α j * (if x j then (1 : ℝ) else 0))
        (Finset.mem_univ i)]
    simp [hi]
  rw [reproductionNumber_eq, reproductionNumber_eq, hsum, one_sub_effectiveness, neg_add,
    exp_add]
  ring

/-- **Absolute reduction.** If intervention `i` is initially off, switching it on gives the
signed reduction `eᵢ R`, where `R` is the reproduction number before the switch. For a fixed
effect its magnitude is proportional to `R`; it is negative when `eᵢ < 0` and `R > 0`, and zero
when `αᵢ = 0`.

Source: Brauner et al. (2021), Materials and methods, "Model" (the remark on absolute effects). -/
theorem reproductionNumber_sub_update_true [Fintype ι] [DecidableEq ι] (R₀ : ℝ) (α : ι → ℝ)
    {x : ι → Bool} {i : ι} (hi : x i = false) :
    reproductionNumber R₀ α x - reproductionNumber R₀ α (Function.update x i true) =
      effectiveness (α i) * reproductionNumber R₀ α x := by
  rw [reproductionNumber_update_true R₀ α hi]
  ring

/-- **Joint effectiveness.** `e_A = 1 - exp (-∑_{i ∈ A} αᵢ)`.

Source: derived here. -/
theorem jointEffectiveness_eq (α : ι → ℝ) (A : Finset ι) :
    jointEffectiveness α A = 1 - exp (-∑ i ∈ A, α i) := by
  simp only [jointEffectiveness, one_sub_effectiveness, ← Real.exp_sum, Finset.sum_neg_distrib]

/-- **Joint effectiveness, lower bound.** With nonnegative effects, each intervention of `A` is
at most as effective as `A`: `eᵢ ≤ e_A` for every `i ∈ A`, so `max_{i ∈ A} eᵢ ≤ e_A` for
nonempty `A`.

Source: derived here. -/
theorem effectiveness_le_jointEffectiveness {α : ι → ℝ} {A : Finset ι}
    (hα : ∀ j ∈ A, 0 ≤ α j) {i : ι} (hi : i ∈ A) :
    effectiveness (α i) ≤ jointEffectiveness α A := by
  rw [jointEffectiveness_eq, effectiveness]
  have := Finset.single_le_sum hα hi
  linarith [exp_le_exp.mpr (neg_le_neg this)]

/-- **Joint effectiveness, union bound.** With nonnegative effects, `e_A ≤ ∑_{i ∈ A} eᵢ`.

Source: derived here. -/
theorem jointEffectiveness_le_sum {α : ι → ℝ} {A : Finset ι} (hα : ∀ j ∈ A, 0 ≤ α j) :
    jointEffectiveness α A ≤ ∑ i ∈ A, effectiveness (α i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [jointEffectiveness]
  | insert j A hj ih =>
    have ih' := ih fun k hk => hα k (Finset.mem_insert_of_mem hk)
    rw [jointEffectiveness] at ih' ⊢
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hP : ∏ k ∈ A, (1 - effectiveness (α k)) = exp (-∑ k ∈ A, α k) := by
      simp only [one_sub_effectiveness, ← Real.exp_sum, Finset.sum_neg_distrib]
    have hP1 : ∏ k ∈ A, (1 - effectiveness (α k)) ≤ 1 := by
      rw [hP, exp_le_one_iff, neg_nonpos]
      exact Finset.sum_nonneg fun k hk => hα k (Finset.mem_insert_of_mem hk)
    have hej : 0 ≤ effectiveness (α j) := by
      rw [effectiveness, sub_nonneg, exp_le_one_iff, neg_nonpos]
      exact hα j (Finset.mem_insert_self j A)
    nlinarith [mul_nonneg hej (sub_nonneg.mpr hP1)]

/-- **Control threshold.** For a baseline `R₀ > 0` and exactly the interventions of `A` active,
the reproduction number is below `1` iff `∑_{i ∈ A} αᵢ > log R₀`.

Source: derived here. -/
theorem reproductionNumber_lt_one_iff [Fintype ι] [DecidableEq ι] {R₀ : ℝ} (hR₀ : 0 < R₀)
    (α : ι → ℝ) (A : Finset ι) :
    reproductionNumber R₀ α (fun i => decide (i ∈ A)) < 1 ↔ log R₀ < ∑ i ∈ A, α i := by
  have hsum : ∑ i, α i * (if decide (i ∈ A) = true then (1 : ℝ) else 0) = ∑ i ∈ A, α i := by
    simp only [decide_eq_true_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter]
  rw [reproductionNumber_eq, hsum, ← log_lt_log_iff (by positivity) one_pos,
    log_mul hR₀.ne' (exp_pos _).ne', log_exp, log_one]
  constructor <;> intro h <;> linarith

/-- The centred Gaussian law has `0` as its only median, also for variance `0`, where it is the
point mass at `0`. -/
private theorem isMedian_gaussianReal_zero_iff (v : ℝ≥0) {z : ℝ} :
    IsMedian (gaussianReal 0 v) z ↔ z = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var]
    simp only [IsMedian, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Ici, Set.indicator, Set.mem_Iic, Set.mem_Ici,
      Pi.one_apply]
    constructor
    · rintro ⟨h₁, h₂⟩
      by_contra hz
      rcases lt_or_gt_of_ne hz with hz | hz
      · simp [not_le.mpr hz] at h₁
        linarith
      · simp [not_le.mpr hz] at h₂
        linarith
    · rintro rfl
      norm_num
  · have hIic : ∀ y, (gaussianReal 0 v).real (Set.Iic y) = cdf (gaussianReal 0 v) y :=
      fun y => (cdf_eq_real _ y).symm
    have hIci : ∀ y, (gaussianReal 0 v).real (Set.Ici y) = 1 - cdf (gaussianReal 0 v) y := by
      intro y
      rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio,
        measureReal_Iio_gaussianReal 0 y hv, cdf_gaussianReal_eq_std 0 y hv]
    have hzero : cdf (gaussianReal 0 v) 0 = 1 / 2 := by
      rw [cdf_gaussianReal_eq_std 0 0 hv, sub_zero, zero_div, cdf_gaussianReal_zero]
    have hmono := strictMono_cdf_gaussianReal 0 hv
    simp only [IsMedian, hIic, hIci]
    constructor
    · rintro ⟨h₁, h₂⟩
      have heq : cdf (gaussianReal 0 v) z = cdf (gaussianReal 0 v) 0 := by
        rw [hzero]
        linarith
      exact hmono.injective heq
    · rintro rfl
      rw [hzero]
      norm_num

/-- **Median effectiveness.** If the effect is `α + z` with `z ∼ N(0, v)`, the median of the
effectiveness `1 - exp (-(α + z))` is `1 - exp (-α)`, and it is the only median.

Source: derived here from Brauner et al. (2021), Materials and methods, "Model". -/
theorem isMedian_map_effectiveness_gaussianReal_iff (α : ℝ) (v : ℝ≥0) {m : ℝ} :
    IsMedian ((gaussianReal 0 v).map fun z => effectiveness (α + z)) m ↔
      m = effectiveness α := by
  have hf : Measurable fun z : ℝ => effectiveness (α + z) := by
    unfold effectiveness
    fun_prop
  unfold IsMedian
  rw [map_measureReal_apply hf measurableSet_Iic, map_measureReal_apply hf measurableSet_Ici]
  rcases le_or_gt 1 m with h1 | h1
  · have hempty : (fun z => effectiveness (α + z)) ⁻¹' Set.Ici m = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_le]
      exact (effectiveness_lt_one _).trans_le h1
    rw [hempty, measureReal_empty]
    constructor
    · rintro ⟨_, h⟩
      norm_num at h
    · intro h
      linarith [effectiveness_lt_one α]
  · have hpos : 0 < 1 - m := by linarith
    have hIic : (fun z => effectiveness (α + z)) ⁻¹' Set.Iic m = Set.Iic (-α - log (1 - m)) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iic, effectiveness]
      rw [sub_le_comm, ← log_le_iff_le_exp hpos]
      constructor <;> intro h <;> linarith
    have hIci : (fun z => effectiveness (α + z)) ⁻¹' Set.Ici m = Set.Ici (-α - log (1 - m)) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ici, effectiveness]
      rw [le_sub_comm, ← le_log_iff_exp_le hpos]
      constructor <;> intro h <;> linarith
    rw [hIic, hIci]
    change IsMedian (gaussianReal 0 v) _ ↔ _
    rw [isMedian_gaussianReal_zero_iff]
    constructor
    · intro h0
      have hlog : log (1 - m) = -α := by linarith
      have h1m : 1 - m = exp (-α) := by rw [← hlog, exp_log hpos]
      rw [effectiveness]
      linarith
    · intro hm
      rw [hm, one_sub_effectiveness, log_exp]
      ring

/-- **Mean effectiveness.** If the effect is `α + z` with `z ∼ N(0, v)`, the mean
effectiveness is `1 - exp (-α + v / 2)`.

Source: derived here from Brauner et al. (2021), Materials and methods, "Model". -/
theorem integral_effectiveness_gaussianReal (α : ℝ) (v : ℝ≥0) :
    ∫ z, effectiveness (α + z) ∂(gaussianReal 0 v) = 1 - exp (-α + v / 2) := by
  have hmgf : ∫ z, exp (-1 * z) ∂(gaussianReal 0 v) = exp (v / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) (-1)
    simp only [mgf, id] at h
    rw [h]
    congr 1
    ring
  have hint : Integrable (fun z => exp (-α) * exp (-1 * z)) (gaussianReal 0 v) :=
    (integrable_exp_mul_gaussianReal (-1)).const_mul _
  have hfun : (fun z => effectiveness (α + z)) = fun z => 1 - exp (-α) * exp (-1 * z) := by
    funext z
    rw [effectiveness, ← exp_add]
    ring_nf
  rw [hfun, integral_sub (integrable_const 1) hint, integral_const, integral_const_mul, hmgf,
    ← exp_add]
  simp

/-- **The mean effectiveness is below the median.** For an effect `α + z` with centred Gaussian
noise `z` of variance `v > 0`, the mean effectiveness is strictly less than its median
`1 - exp (-α)`.

Source: derived here. -/
theorem integral_effectiveness_gaussianReal_lt (α : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    ∫ z, effectiveness (α + z) ∂(gaussianReal 0 v) < effectiveness α := by
  rw [integral_effectiveness_gaussianReal, effectiveness]
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  linarith [exp_lt_exp.mpr (show -α < -α + (v : ℝ) / 2 by linarith)]

/-- **Growth rate.** For a gamma generation interval of shape `a > 0` and rate `b > 0` and a
reproduction number `R > 0`, the growth rate `r = b (R^{1/a} - 1)` exceeds `-b` and solves the
Euler–Lotka equation with reproduction number `R`.

Source: derived here from the Euler–Lotka relation for a gamma generation interval. -/
theorem growthRate_spec {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) :
    -b < growthRate a b R ∧
      MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber (gammaMeasure a b)
        (growthRate a b R) = R := by
  have hroot : 0 < R ^ (1 / a) := rpow_pos_of_pos hR _
  have hgt : -b < growthRate a b R := by
    rw [growthRate]
    nlinarith
  refine ⟨hgt, ?_⟩
  rw [MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber_gammaMeasure ha hb hgt]
  have h1 : 1 + growthRate a b R / b = R ^ (1 / a) := by
    rw [growthRate]
    field_simp
    ring
  rw [h1, ← rpow_mul hR.le, one_div_mul_cancel ha.ne', rpow_one]

/-- **Uniqueness of the growth rate.** A growth rate `r > -b` whose Euler–Lotka reproduction
number for the gamma generation interval of shape `a > 0` and rate `b > 0` is `R` equals
`b (R^{1/a} - 1)`.

Source: derived here from the Euler–Lotka relation for a gamma generation interval. -/
theorem eq_growthRate {a b R r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : -b < r)
    (h : MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber (gammaMeasure a b) r = R) :
    r = growthRate a b R := by
  rw [MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber_gammaMeasure ha hb hr] at h
  have hpos : 0 < 1 + r / b := by
    have : -1 < r / b := by rwa [lt_div_iff₀ hb, neg_one_mul]
    linarith
  have hroot : 1 + r / b = R ^ (1 / a) := by
    rw [← h, ← rpow_mul hpos.le, mul_one_div_cancel ha.ne', rpow_one]
  rw [growthRate, ← hroot]
  field_simp
  ring

/-- **Effect of one intervention on the growth rate.** For a baseline `R₀ > 0` and `b > 0`,
changing intervention `i` from off to on multiplies `1 + r / b` by `exp (-αᵢ / a)`, where `r`
is `growthRate`. For `a > 0` it is the epidemic growth rate corresponding to that reproduction
number for a gamma generation interval of shape `a` and rate `b`.

Source: derived here. -/
theorem one_add_growthRate_div_update_true [Fintype ι] [DecidableEq ι] {a b R₀ : ℝ} (hb : 0 < b)
    (hR₀ : 0 < R₀) (α : ι → ℝ) {x : ι → Bool} {i : ι} (hi : x i = false) :
    1 + growthRate a b (reproductionNumber R₀ α (Function.update x i true)) / b =
      exp (-α i / a) * (1 + growthRate a b (reproductionNumber R₀ α x) / b) := by
  rw [reproductionNumber_update_true R₀ α hi, one_sub_effectiveness]
  have hR := reproductionNumber_pos hR₀ α x
  simp only [growthRate]
  field_simp
  rw [mul_rpow (exp_pos _).le hR.le, ← exp_mul]
  ring_nf

end Domains.Biology.Epidemiology.LogLinearInterventionEffects
