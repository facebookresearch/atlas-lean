/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathlibExt.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# The continuous General Lotto game

Two colonels with budgets $0 < a \le b$ each choose the law of a nonnegative amount with
mean at most their own budget (a plan); the two amounts are drawn independently, and the larger
amount wins. The
payoff of the first colonel is the probability of winning minus the probability of losing,
$P(X > Y) - P(X < Y)$, under the product of the two laws. The value of this zero-sum game is
$a/b - 1$. For $b > 0$ and every budget $a$, the uniform law on $[0, 2b]$ holds the first colonel
to at most $a/b - 1$. For $0 < a \le b$, the law with mass $1 - a/b$ at $0$ and mass $a/b$ spread
uniformly over $[0, 2b]$ guarantees the first colonel at least $a/b - 1$.

* `payoff`: the probability of winning minus the probability of losing, for two laws.
* `IsPlan`, `uniformPlan`, `weakPlan`: plans with a budget, the uniform law on $[0, 2b]$, and the
  mixture of the mass at $0$ with the uniform law.
* `payoff_uniformPlan_le`: for $b > 0$ and every budget $a$, every plan with budget $a$ has payoff
  at most $a/b - 1$ against the uniform law on $[0, 2b]$.
* `isPlan_weakPlan_and_le_payoff`: for $0 < a \le b$, the mixture is a plan of mean $a$ that has
  payoff at least $a/b - 1$ against every plan with budget $b$.
* `value`: for $0 < a \le b$, $a/b - 1$ is the largest payoff the colonel with budget $a$ can
  guarantee and the least payoff to which the colonel with budget $b$ can hold every such plan.
* `winProb_loseProb_optimal`: for $0 < a \le b$, when the colonel with budget $a$ plays the
  mixture and the other the uniform law, the first wins with probability $a/(2b)$ and loses
  with probability $1 - a/(2b)$.

**Reading.** A plan can be read as the troops a colonel sends to one of many fronts, with an average
at most the budget, and the payoff as the share of fronts won minus the share lost. With twice
the budget against it ($b = 2a$), the weaker colonel's mixture assigns probability one half to
zero on a given front and, against the uniform law, wins with probability one quarter and loses
with probability three quarters. With equal budgets the value is $0$.

## References

* R. M. Bell and T. M. Cover, *Competitive optimality of logarithmic investment*, Mathematics of
  Operations Research 5(2) (1980), 161–166.
* S. Hart, *Discrete Colonel Blotto and General Lotto games*, International Journal of Game Theory
  36 (2008), 441–460.
* N. Sahuguet and N. Persico, *Campaign spending regulation in a model of redistributive politics*,
  Journal of Economic Theory 128(1) (2006), 95–124.
* B. Roberson, *The Colonel Blotto game*, Economic Theory 29(1) (2006), 1–24.
-/

@[expose] public section

namespace MathlibExt.GameTheory.GeneralLotto

open MeasureTheory ProbabilityTheory Set

/-- **The payoff of two laws.** For laws $\mu$ and $\nu$ of the amounts $X$ and $Y$ of the two
colonels, drawn independently, the payoff of the first colonel is $P(X > Y) - P(X < Y)$ under the
product law $\mu \otimes \nu$: the probability of winning minus the probability of losing.

Source: in substance R. M. Bell and T. M. Cover, *Competitive optimality of logarithmic investment*,
Mathematics of Operations Research 5(2) (1980), 161–166; the name General Lotto is that of S. Hart,
*Discrete Colonel Blotto and General Lotto games*, International Journal of Game Theory 36 (2008),
441–460. -/
noncomputable def payoff (μ ν : Measure ℝ) : ℝ :=
  (μ.prod ν).real {p | p.2 < p.1} - (μ.prod ν).real {p | p.1 < p.2}

/-- **A plan with budget $a$.** A probability law on the real line with no mass on the negative
numbers, an integrable identity and a mean at most $a$.

Source: in substance S. Hart, *Discrete Colonel Blotto and General Lotto games*, International
Journal of Game Theory 36 (2008), 441–460, for the constraint on the mean. -/
structure IsPlan (μ : Measure ℝ) (a : ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  nonneg : μ (Iio 0) = 0
  integrable : Integrable (fun x => x) μ
  mean_le : ∫ x, x ∂μ ≤ a

/-- **The uniform plan.** For $b > 0$, the uniform law on $[0, 2b]$, the Lebesgue measure on that
interval divided by its length.

Source: in substance R. M. Bell and T. M. Cover, *Competitive optimality of logarithmic investment*,
Mathematics of Operations Research 5(2) (1980), 161–166, for equal budgets. -/
noncomputable def uniformPlan (b : ℝ) : Measure ℝ := volume[|Icc 0 (2 * b)]

/-- **The weak plan.** For $0 < a \le b$, the law with mass $1 - a/b$ at $0$ and mass $a/b$
spread uniformly over $[0, 2b]$.

Source: in substance N. Sahuguet and N. Persico, *Campaign spending regulation in a model of
redistributive politics*, Journal of Economic Theory 128(1) (2006), 95–124, for unequal budgets. -/
noncomputable def weakPlan (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - a / b) • Measure.dirac 0 + ENNReal.ofReal (a / b) • uniformPlan b

/-! ### The payoff -/

-- The score of two amounts.
private noncomputable def duel (x y : ℝ) : ℝ := if y < x then 1 else if x < y then -1 else 0

-- The score of a duel is measurable.
private theorem measurable_duel : Measurable fun p : ℝ × ℝ => duel p.1 p.2 := by
  unfold duel
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
      measurable_const)

-- The score of a duel is the indicator of a win minus that of a loss.
private theorem duel_eq_indicator (x y : ℝ) :
    duel x y = (Iio x).indicator 1 y - (Ioi x).indicator 1 y := by
  unfold duel
  by_cases h1 : y < x
  · have h2 : ¬ x < y := fun h => lt_asymm h h1
    simp [h1, h2]
  · by_cases h2 : x < y
    · simp [h1, h2]
    · simp [h1, h2]

-- The same identity, read as a function of the first coordinate.
private theorem duel_eq_indicator' (x y : ℝ) :
    duel x y = (Ioi y).indicator 1 x - (Iio y).indicator 1 x := by
  unfold duel
  by_cases h1 : y < x
  · have h2 : ¬ x < y := fun h => lt_asymm h h1
    simp [h1, h2]
  · by_cases h2 : x < y
    · simp [h1, h2]
    · simp [h1, h2]

-- The score of a duel is integrable against every product of finite measures.
private theorem integrable_duel (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun p : ℝ × ℝ => duel p.1 p.2) (μ.prod ν) := by
  refine Integrable.of_bound measurable_duel.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => ?_)
  unfold duel
  split_ifs <;> norm_num

-- Against a finite law, the mean score of a fixed amount `x` is a difference of two masses.
private theorem integral_duel_right (ν : Measure ℝ) [IsFiniteMeasure ν] (x : ℝ) :
    ∫ y, duel x y ∂ν = ν.real (Iio x) - ν.real (Ioi x) := by
  have hI : ∀ s : Set ℝ, MeasurableSet s → Integrable (s.indicator (1 : ℝ → ℝ)) ν :=
    fun s hs => (integrable_const (1 : ℝ)).indicator hs
  simp_rw [duel_eq_indicator x]
  rw [integral_sub (hI _ measurableSet_Iio) (hI _ measurableSet_Ioi),
    integral_indicator_one measurableSet_Iio, integral_indicator_one measurableSet_Ioi]

-- Against a fixed amount `y`, the mean score of a finite law is a difference of two masses.
private theorem integral_duel_left (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) :
    ∫ x, duel x y ∂μ = μ.real (Ioi y) - μ.real (Iio y) := by
  have hI : ∀ s : Set ℝ, MeasurableSet s → Integrable (s.indicator (1 : ℝ → ℝ)) μ :=
    fun s hs => (integrable_const (1 : ℝ)).indicator hs
  simp_rw [duel_eq_indicator' _ y]
  rw [integral_sub (hI _ measurableSet_Ioi) (hI _ measurableSet_Iio),
    integral_indicator_one measurableSet_Ioi, integral_indicator_one measurableSet_Iio]

-- The payoff is the integral of the score over the product law.
private theorem payoff_eq_integral (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : payoff μ ν = ∫ p, duel p.1 p.2 ∂(μ.prod ν) := by
  have hW : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  have hL : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have h : (fun p : ℝ × ℝ => duel p.1 p.2) =
      fun p => {p : ℝ × ℝ | p.2 < p.1}.indicator 1 p - {p : ℝ × ℝ | p.1 < p.2}.indicator 1 p := by
    funext p
    rw [duel_eq_indicator]
    simp [indicator]
  have hI : ∀ s : Set (ℝ × ℝ), MeasurableSet s →
      Integrable (s.indicator (1 : ℝ × ℝ → ℝ)) (μ.prod ν) :=
    fun s hs => (integrable_const (1 : ℝ)).indicator hs
  unfold payoff
  rw [h, integral_sub (hI _ hW) (hI _ hL), integral_indicator_one hW, integral_indicator_one hL]

/-! ### The uniform plan -/

-- The cut `max 0 (min c x)` of the uniform law on `[0, c]` below `x`.
private noncomputable def cut (c x : ℝ) : ℝ := max 0 (min c x)

private theorem cut_le {c x : ℝ} (hx : 0 ≤ x) : cut c x ≤ x :=
  max_le hx (min_le_right _ _)

private theorem volume_inter_Iio {c : ℝ} (hc : 0 < c) (x : ℝ) :
    volume (Icc 0 c ∩ Iio x) = ENNReal.ofReal (cut c x) := by
  unfold cut
  rcases le_or_gt x 0 with hx | hx
  · have : Icc 0 c ∩ Iio x = ∅ := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1.1, h.2]
    rw [this, measure_empty, min_eq_right (by linarith), max_eq_left hx, ENNReal.ofReal_zero]
  · rcases le_or_gt x c with hxc | hxc
    · have : Icc 0 c ∩ Iio x = Ico 0 x := by
        ext y; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
        constructor
        · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, h2⟩
      rw [this, Real.volume_Ico, min_eq_right hxc, max_eq_right hx.le, sub_zero]
    · have : Icc 0 c ∩ Iio x = Icc 0 c := by
        ext y; simp only [mem_inter_iff, mem_Icc, mem_Iio, and_iff_left_iff_imp]
        intro h; linarith [h.2]
      rw [this, Real.volume_Icc, min_eq_left hxc.le, max_eq_right hc.le, sub_zero]

private theorem volume_inter_Ioi {c : ℝ} (hc : 0 < c) (x : ℝ) :
    volume (Icc 0 c ∩ Ioi x) = ENNReal.ofReal (c - cut c x) := by
  unfold cut
  rcases lt_or_ge x 0 with hx | hx
  · have : Icc 0 c ∩ Ioi x = Icc 0 c := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Ioi, and_iff_left_iff_imp]
      intro h; linarith [h.1]
    rw [this, Real.volume_Icc, min_eq_right (by linarith), max_eq_left hx.le, sub_zero]
  · rcases le_or_gt x c with hxc | hxc
    · have : Icc 0 c ∩ Ioi x = Ioc x c := by
        ext y; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
        constructor
        · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
      rw [this, Real.volume_Ioc, min_eq_right hxc, max_eq_right hx]
    · have : Icc 0 c ∩ Ioi x = ∅ := by
        ext y; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_empty_iff_false, iff_false]
        intro h; linarith [h.1.2, h.2]
      rw [this, measure_empty, min_eq_left hxc.le, max_eq_right hc.le, sub_self,
        ENNReal.ofReal_zero]

private theorem uniformPlan_apply (b : ℝ) (t : Set ℝ) :
    uniformPlan b t = (ENNReal.ofReal (2 * b))⁻¹ * volume (Icc 0 (2 * b) ∩ t) := by
  unfold uniformPlan
  rw [cond_apply measurableSet_Icc, Real.volume_Icc, sub_zero]

private theorem uniformPlan_real_Iio {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (uniformPlan b).real (Iio x) = cut (2 * b) x / (2 * b) := by
  have hc : (0 : ℝ) < 2 * b := by linarith
  have h0 : 0 ≤ cut (2 * b) x := le_max_left _ _
  rw [measureReal_def, uniformPlan_apply b, volume_inter_Iio hc, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal h0]
  ring

private theorem uniformPlan_real_Ioi {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (uniformPlan b).real (Ioi x) = (2 * b - cut (2 * b) x) / (2 * b) := by
  have hc : (0 : ℝ) < 2 * b := by linarith
  have hcut : cut (2 * b) x ≤ 2 * b := max_le hc.le (min_le_left _ _)
  rw [measureReal_def, uniformPlan_apply b, volume_inter_Ioi hc, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal (by linarith)]
  ring

private theorem isProbabilityMeasure_uniformPlan {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (uniformPlan b) := by
  unfold uniformPlan
  refine cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Icc]; simp; linarith
  · rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top

private theorem integral_uniformPlan {b : ℝ} (hb : 0 < b) (f : ℝ → ℝ) :
    ∫ x, f x ∂(uniformPlan b) = (2 * b)⁻¹ * ∫ x in Icc 0 (2 * b), f x := by
  have hc : (0 : ℝ) < 2 * b := by linarith
  unfold uniformPlan ProbabilityTheory.cond
  rw [integral_smul_measure, Real.volume_Icc, sub_zero, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hc.le, smul_eq_mul]

private theorem setIntegral_id_Icc {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in Icc 0 c, x = c ^ 2 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc, integral_id]
  ring

private theorem integrable_id_uniformPlan {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x) (uniformPlan b) := by
  have := isProbabilityMeasure_uniformPlan hb
  refine Integrable.of_bound measurable_id.aestronglyMeasurable (2 * b) ?_
  have h0 : uniformPlan b (Icc 0 (2 * b))ᶜ = 0 := by
    rw [uniformPlan_apply b]
    simp
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
  simp only [mem_compl_iff, not_not, mem_Icc] at hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

private theorem integral_id_uniformPlan {b : ℝ} (hb : 0 < b) :
    ∫ x, x ∂(uniformPlan b) = b := by
  have hu : pdf.IsUniform (fun x : ℝ => x) (Icc 0 (2 * b)) (uniformPlan b) := HasLaw.id
  have h := pdf.IsUniform.integral_of_Icc (show (0 : ℝ) < 2 * b by linarith) hu
  rw [h]
  ring

private theorem isPlan_uniformPlan {b : ℝ} (hb : 0 < b) : IsPlan (uniformPlan b) b where
  isProbabilityMeasure := isProbabilityMeasure_uniformPlan hb
  nonneg := by
    rw [uniformPlan_apply b]
    have : Icc 0 (2 * b) ∩ Iio 0 = ∅ := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1.1, h.2]
    rw [this, measure_empty, mul_zero]
  integrable := integrable_id_uniformPlan hb
  mean_le := (integral_id_uniformPlan hb).le

-- The mean score of an amount `x` against the uniform plan.
private theorem integral_duel_uniformPlan_right {b : ℝ} (hb : 0 < b) (x : ℝ) :
    ∫ y, duel x y ∂(uniformPlan b) = (2 * cut (2 * b) x - 2 * b) / (2 * b) := by
  have := isProbabilityMeasure_uniformPlan hb
  rw [integral_duel_right, uniformPlan_real_Iio hb, uniformPlan_real_Ioi hb]
  ring

-- The mean score of the uniform plan against an amount `y`.
private theorem integral_duel_uniformPlan_left {b : ℝ} (hb : 0 < b) (y : ℝ) :
    ∫ x, duel x y ∂(uniformPlan b) = (2 * b - 2 * cut (2 * b) y) / (2 * b) := by
  have := isProbabilityMeasure_uniformPlan hb
  rw [integral_duel_left, uniformPlan_real_Iio hb, uniformPlan_real_Ioi hb]
  ring

private theorem continuous_cut (c : ℝ) : Continuous (cut c) := by
  unfold cut; fun_prop

/-- **For $b > 0$ and every budget $a$, the uniform law on $[0, 2b]$ holds every plan with budget
$a$ to at most $a/b - 1$.** For $b > 0$, every real $a$ and every plan $\mu$ with budget $a$, the
payoff of $\mu$ against the uniform law on $[0, 2b]$ is at most $a/b - 1$.

Source: in substance R. M. Bell and T. M. Cover, *Competitive optimality of logarithmic investment*,
Mathematics of Operations Research 5(2) (1980), 161–166, for equal budgets, and N. Sahuguet and
N. Persico, *Campaign spending regulation in a model of redistributive politics*, Journal of
Economic Theory 128(1) (2006), 95–124, for unequal budgets. -/
theorem payoff_uniformPlan_le {a b : ℝ} (hb : 0 < b) {μ : Measure ℝ} (hμ : IsPlan μ a) :
    payoff μ (uniformPlan b) ≤ a / b - 1 := by
  have := hμ.isProbabilityMeasure
  have := isProbabilityMeasure_uniformPlan hb
  have hg : (fun x => ∫ y, duel x y ∂(uniformPlan b)) =
      fun x => (2 * cut (2 * b) x - 2 * b) / (2 * b) :=
    funext (integral_duel_uniformPlan_right hb)
  have hgint : Integrable (fun x => (2 * cut (2 * b) x - 2 * b) / (2 * b)) μ := by
    have hcm : Measurable (cut (2 * b)) := (continuous_cut _).measurable
    refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    have h1 : 0 ≤ cut (2 * b) x := le_max_left _ _
    have h2 : cut (2 * b) x ≤ 2 * b := max_le (by linarith) (min_le_left _ _)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · rw [le_div_iff₀ (by linarith)]; linarith
    · rw [div_le_iff₀ (by linarith)]; linarith
  have hlin : Integrable (fun x => x / b - 1) μ :=
    (hμ.integrable.div_const b).sub (integrable_const 1)
  have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ.nonneg] with x hx
    simpa using hx
  calc payoff μ (uniformPlan b) = ∫ x, (2 * cut (2 * b) x - 2 * b) / (2 * b) ∂μ := by
        rw [payoff_eq_integral, integral_prod _ (integrable_duel μ (uniformPlan b))]
        exact congrArg (fun g => ∫ x, g x ∂μ) hg
    _ ≤ ∫ x, (x / b - 1) ∂μ := by
        refine integral_mono_ae hgint hlin ?_
        filter_upwards [hae] with x hx
        have := cut_le (c := 2 * b) hx
        rw [div_le_iff₀ (by linarith)]
        have : x / b * (2 * b) = 2 * x := by field_simp
        nlinarith
    _ = (∫ x, x ∂μ) / b - 1 := by
        rw [integral_sub (hμ.integrable.div_const b) (integrable_const 1), integral_div,
          integral_const, probReal_univ, one_smul]
    _ ≤ a / b - 1 := by
        have := hμ.mean_le
        gcongr

/-! ### The weak plan -/

private theorem weakPlan_apply {a b : ℝ} (t : Set ℝ) :
    weakPlan a b t = ENNReal.ofReal (1 - a / b) * Measure.dirac 0 t +
      ENNReal.ofReal (a / b) * uniformPlan b t := by
  simp [weakPlan]

private theorem isProbabilityMeasure_weakPlan {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IsProbabilityMeasure (weakPlan a b) := by
  have hb : 0 < b := ha.trans_le hab
  have := isProbabilityMeasure_uniformPlan hb
  have hp : a / b ≤ 1 := (div_le_one hb).2 hab
  constructor
  rw [weakPlan_apply, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (by linarith) (div_nonneg ha.le hb.le)]
  simp

private theorem integral_weakPlan {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Integrable f (uniformPlan b)) :
    ∫ x, f x ∂(weakPlan a b) = (1 - a / b) * f 0 + a / b * ∫ x, f x ∂(uniformPlan b) := by
  have hb : 0 < b := ha.trans_le hab
  have hp : a / b ≤ 1 := (div_le_one hb).2 hab
  unfold weakPlan
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (div_nonneg ha.le hb.le),
    smul_eq_mul, smul_eq_mul]
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact hf.smul_measure ENNReal.ofReal_ne_top

-- The mean score of the weak plan against an amount `y`.
private theorem integral_duel_weakPlan_left {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (y : ℝ) :
    ∫ x, duel x y ∂(weakPlan a b) =
      (1 - a / b) * duel 0 y + a / b * ((2 * b - 2 * cut (2 * b) y) / (2 * b)) := by
  have hb : 0 < b := ha.trans_le hab
  have := isProbabilityMeasure_uniformPlan hb
  rw [integral_weakPlan ha hab, integral_duel_uniformPlan_left hb]
  refine Integrable.of_bound ((measurable_duel.comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [duel]
  split_ifs <;> norm_num

/-- **For $0 < a \le b$, the mixture of the mass at $0$ with the uniform law guarantees at least
$a/b - 1$.** For $0 < a \le b$, the law with mass $1 - a/b$ at $0$ and mass $a/b$ spread uniformly
over $[0, 2b]$ is a plan with budget $a$ and mean exactly $a$, and its payoff against every plan
with budget $b$ is at least $a/b - 1$.

Source: in substance N. Sahuguet and N. Persico, *Campaign spending regulation in a model of
redistributive politics*, Journal of Economic Theory 128(1) (2006), 95–124. -/
theorem isPlan_weakPlan_and_le_payoff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IsPlan (weakPlan a b) a ∧ ∫ x, x ∂(weakPlan a b) = a ∧
      ∀ ν, IsPlan ν b → a / b - 1 ≤ payoff (weakPlan a b) ν := by
  have hb : 0 < b := ha.trans_le hab
  have hp : a / b ≤ 1 := (div_le_one hb).2 hab
  have hp0 : 0 ≤ a / b := div_nonneg ha.le hb.le
  have := isProbabilityMeasure_uniformPlan hb
  have hW := isProbabilityMeasure_weakPlan ha hab
  have hmean : ∫ x, x ∂(weakPlan a b) = a := by
    rw [integral_weakPlan ha hab (integrable_id_uniformPlan hb), integral_id_uniformPlan hb]
    field_simp
    ring
  refine ⟨⟨hW, ?_, ?_, hmean.le⟩, hmean, fun ν hν => ?_⟩
  · rw [weakPlan_apply, (isPlan_uniformPlan hb).nonneg]
    simp
  · unfold weakPlan
    refine Integrable.add_measure ?_ ?_
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_id_uniformPlan hb).smul_measure ENNReal.ofReal_ne_top
  · have := hν.isProbabilityMeasure
    have hh : (fun y => ∫ x, duel x y ∂(weakPlan a b)) = fun y =>
        (1 - a / b) * duel 0 y + a / b * ((2 * b - 2 * cut (2 * b) y) / (2 * b)) :=
      funext (integral_duel_weakPlan_left ha hab)
    have hduel0 : Measurable fun y => duel 0 y :=
      measurable_duel.comp (measurable_const.prodMk measurable_id)
    have hhint : Integrable (fun y =>
        (1 - a / b) * duel 0 y + a / b * ((2 * b - 2 * cut (2 * b) y) / (2 * b))) ν := by
      have hcm : Measurable (cut (2 * b)) := (continuous_cut _).measurable
      refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 3
        (Filter.Eventually.of_forall fun y => ?_)
      have h1 : 0 ≤ cut (2 * b) y := le_max_left _ _
      have h2 : cut (2 * b) y ≤ 2 * b := max_le (by linarith) (min_le_left _ _)
      have hd : |duel 0 y| ≤ 1 := by unfold duel; split_ifs <;> norm_num
      have hq : |(2 * b - 2 * cut (2 * b) y) / (2 * b)| ≤ 1 := by
        rw [abs_le]; constructor
        · rw [le_div_iff₀ (by linarith)]; linarith
        · rw [div_le_iff₀ (by linarith)]; linarith
      rw [Real.norm_eq_abs]
      calc |(1 - a / b) * duel 0 y + a / b * ((2 * b - 2 * cut (2 * b) y) / (2 * b))|
          ≤ |(1 - a / b) * duel 0 y| + |a / b * ((2 * b - 2 * cut (2 * b) y) / (2 * b))| :=
            abs_add_le _ _
        _ ≤ 1 * 1 + 1 * 1 := by
            rw [abs_mul, abs_mul]
            gcongr
            · rw [abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_nonneg hp0]; exact hp
        _ ≤ 3 := by norm_num
    have hlin : Integrable (fun y => 2 * (a / b) - 1 - a / b * (y / b)) ν :=
      (integrable_const _).sub ((hν.integrable.div_const b).const_mul _)
    have hae : ∀ᵐ y ∂ν, 0 ≤ y := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν.nonneg] with y hy
      simpa using hy
    calc a / b - 1 ≤ 2 * (a / b) - 1 - a / b * ((∫ y, y ∂ν) / b) := by
          have hm := hν.mean_le
          have : (∫ y, y ∂ν) / b ≤ 1 := (div_le_one hb).2 hm
          nlinarith
      _ = ∫ y, (2 * (a / b) - 1 - a / b * (y / b)) ∂ν := by
          rw [integral_sub (integrable_const _) ((hν.integrable.div_const b).const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul, integral_div]
      _ ≤ ∫ y, ((1 - a / b) * duel 0 y + a / b * ((2 * b - 2 * cut (2 * b) y) / (2 * b))) ∂ν := by
          refine integral_mono_ae hlin hhint ?_
          filter_upwards [hae] with y hy
          have hc := cut_le (c := 2 * b) hy
          have hd : -1 ≤ duel 0 y := by unfold duel; split_ifs <;> norm_num
          have hq : 1 - y / b ≤ (2 * b - 2 * cut (2 * b) y) / (2 * b) := by
            rw [le_div_iff₀ (by linarith)]
            have : (1 - y / b) * (2 * b) = 2 * b - 2 * y := by field_simp
            linarith
          nlinarith [mul_le_mul_of_nonneg_left hq hp0]
      _ = payoff (weakPlan a b) ν := by
          have := hν.isProbabilityMeasure
          rw [payoff_eq_integral, integral_prod_symm _ (integrable_duel _ _)]
          exact (congrArg (fun g => ∫ y, g y ∂ν) hh).symm

/-- **For $0 < a \le b$, the value of the continuous General Lotto game is $a/b - 1$.** For
$0 < a \le b$, the largest payoff that the colonel with budget $a$ can guarantee against every plan
with budget $b$ is $a/b - 1$, and the least payoff to which the colonel with budget $b$ can hold
every plan with budget $a$ is also $a/b - 1$.

Source: in substance R. M. Bell and T. M. Cover, *Competitive optimality of logarithmic investment*,
Mathematics of Operations Research 5(2) (1980), 161–166, for equal budgets, and N. Sahuguet and
N. Persico, *Campaign spending regulation in a model of redistributive politics*, Journal of
Economic Theory 128(1) (2006), 95–124, for unequal budgets. -/
theorem value {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IsGreatest {v | ∃ μ, IsPlan μ a ∧ ∀ ν, IsPlan ν b → v ≤ payoff μ ν} (a / b - 1) ∧
      IsLeast {v | ∃ ν, IsPlan ν b ∧ ∀ μ, IsPlan μ a → payoff μ ν ≤ v} (a / b - 1) := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨hW, -, hguar⟩ := isPlan_weakPlan_and_le_payoff ha hab
  refine ⟨⟨⟨weakPlan a b, hW, hguar⟩, ?_⟩, ⟨⟨uniformPlan b, isPlan_uniformPlan hb,
    fun μ hμ => payoff_uniformPlan_le hb hμ⟩, ?_⟩⟩
  · rintro v ⟨μ, hμ, hv⟩
    exact (hv _ (isPlan_uniformPlan hb)).trans (payoff_uniformPlan_le hb hμ)
  · rintro v ⟨ν, hν, hv⟩
    exact (hguar ν hν).trans (hv _ hW)

-- The win probability against a law is the mean of its mass below the amount played.
private theorem winProb_eq (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.prod ν).real {p | p.2 < p.1} = ∫ x, ν.real (Iio x) ∂μ := by
  have hW : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  have hI : Integrable ({p : ℝ × ℝ | p.2 < p.1}.indicator (1 : ℝ × ℝ → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hW
  rw [← integral_indicator_one hW, integral_prod _ hI]
  congr 1
  funext x
  rw [← integral_indicator_one measurableSet_Iio]
  rfl

/-- **For $0 < a \le b$, under these two optimal plans the colonel with budget $a$ wins with
probability $a/(2b)$ and loses with probability $1 - a/(2b)$.** For $0 < a \le b$, when the colonel
with budget $a$ plays the mass $1 - a/b$ at $0$ with mass $a/b$ spread uniformly over $[0, 2b]$ and
the colonel with budget $b$ plays the uniform law on $[0, 2b]$, the first wins with probability
$a/(2b)$ and loses with probability $1 - a/(2b)$.

Source: derived here. -/
theorem winProb_loseProb_optimal {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ((weakPlan a b).prod (uniformPlan b)).real {p | p.2 < p.1} = a / (2 * b) ∧
      ((weakPlan a b).prod (uniformPlan b)).real {p | p.1 < p.2} = 1 - a / (2 * b) := by
  have hb : 0 < b := ha.trans_le hab
  have := isProbabilityMeasure_uniformPlan hb
  have := isProbabilityMeasure_weakPlan ha hab
  obtain ⟨hW, -, hguar⟩ := isPlan_weakPlan_and_le_payoff ha hab
  have hpay : payoff (weakPlan a b) (uniformPlan b) = a / b - 1 :=
    le_antisymm (payoff_uniformPlan_le hb hW) (hguar _ (isPlan_uniformPlan hb))
  have hwin : ((weakPlan a b).prod (uniformPlan b)).real {p | p.2 < p.1} = a / (2 * b) := by
    rw [winProb_eq]
    simp_rw [uniformPlan_real_Iio hb]
    have hint : Integrable (fun x => cut (2 * b) x / (2 * b)) (uniformPlan b) := by
      refine Integrable.of_bound ((continuous_cut _).measurable.div_const _).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun x => ?_)
      have h1 : 0 ≤ cut (2 * b) x := le_max_left _ _
      have h2 : cut (2 * b) x ≤ 2 * b := max_le (by linarith) (min_le_left _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h1 (by linarith)),
        div_le_iff₀ (by linarith)]
      linarith
    rw [integral_weakPlan ha hab hint, integral_uniformPlan hb]
    have hcut0 : cut (2 * b) 0 = 0 := by
      unfold cut; simp [min_eq_right (by linarith : (0 : ℝ) ≤ 2 * b)]
    have hset : ∫ x in Icc 0 (2 * b), cut (2 * b) x / (2 * b) = ∫ x in Icc 0 (2 * b), x / (2 * b) :=
      setIntegral_congr_fun measurableSet_Icc fun x hx => by
        simp only [cut, min_eq_right hx.2, max_eq_right hx.1]
    rw [hcut0, hset, integral_div, setIntegral_id_Icc (by linarith)]
    field_simp
    ring
  refine ⟨hwin, ?_⟩
  have := hpay
  rw [payoff, hwin] at this
  have hb2 : a / (2 * b) = a / b / 2 := by field_simp
  linarith

end MathlibExt.GameTheory.GeneralLotto
