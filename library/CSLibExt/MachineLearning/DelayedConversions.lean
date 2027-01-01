/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# With a delay independent of the conversion, the recorded rate at age $a$ is $p F(a)$

A click converts with probability $p$; when it converts, the conversion arrives after a delay $D$, a
real random variable independent of the conversion, with distribution function $F$. A record made
when the click has age $a$ shows the conversion if and only if the click converts and $D \le a$; the
recorded rate is the probability that a record shows a conversion. For every age $a$ it is $p F(a)$.

* `recorded_rate`: for a delay independent of the conversion, the recorded rate at age $a$ is
  $p F(a)$, and when $p F(a) < 1$, a click whose record shows no conversion converts with
  conditional probability $p (1 - F(a))/(1 - p F(a))$.
* `recorded_rate_uniform_age`: for exponential delays of rate $\lambda > 0$, independent of the
  conversion, and an age uniform on $[0, W]$, $W > 0$, independent of the pair of the conversion and
  the delay, the recorded rate is $p (1 - (1 - e^{-\lambda W})/(\lambda W))$.
* `mean_recorded_count`: for $n$ clicks of fixed ages $a_k$, each converting with probability $p$
  and with a delay independent of its conversion and with distribution function $F$, let $N$ count
  the records that show a conversion. The recorded rate $N/n$ has mean
  $p \cdot \frac1n \sum_k F(a_k)$ (both sides are $0$ for $n = 0$, with Lean's convention
  $x/0 = 0$), and the corrected rate $N / \sum_k F(a_k)$ has mean $p$ when $\sum_k F(a_k) > 0$.

**Reading.** For exponential delays of rate $\lambda = 1/W$, $W > 0$, independent of the conversion,
and an age uniform on $[0, W]$ independent of the pair of the conversion and the delay, the recorded
rate is $p/e$, between $0.36 p$ and $0.37 p$ for $p > 0$ (tests). Under the same assumptions with
ages uniform on $[0, 7]$ days, a campaign that converts $10\%$ of its clicks, with delays of rate
$1/10$ per day, has a smaller recorded rate than a campaign that converts $6\%$, with delays of rate
$1$ per day (tests).

## References

* O. Chapelle, *Modeling Delayed Feedback in Display Advertising*, ACM SIGKDD International
  Conference on Knowledge Discovery and Data Mining (KDD), 2014.
-/

@[expose] public section

namespace Cslib.MachineLearning.DelayedConversions

open MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- The probability of a conversion with a delay in a measurable set, by independence.
omit [IsProbabilityMeasure μ] in
private theorem real_conv_delay {C : Ω → Bool} {D : Ω → ℝ} (hind : IndepFun C D μ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    μ.real {ω | C ω = true ∧ D ω ∈ B} = μ.real {ω | C ω = true} * μ.real (D ⁻¹' B) := by
  have h := hind.measure_inter_preimage_eq_mul {true} B (measurableSet_singleton _) hB
  have hs : {ω | C ω = true ∧ D ω ∈ B} = C ⁻¹' {true} ∩ D ⁻¹' B := by ext ω; simp
  rw [hs, measureReal_def, h, ENNReal.toReal_mul]
  rfl

-- The distribution function of the delay as a probability.
private theorem cdf_map_eq {D : Ω → ℝ} (hD : Measurable D) (e : ℝ) :
    cdf (μ.map D) e = μ.real {ω | D ω ≤ e} := by
  rw [cdf_eq_real, map_measureReal_apply hD measurableSet_Iic]
  rfl

/-- **For a delay independent of the conversion, the recorded rate at age $a$ is $p F(a)$, and when
$p F(a) < 1$ a click whose record shows no conversion converts with conditional probability
$p (1 - F(a))/(1 - p F(a))$.** On a probability space, let $C$ be the conversion indicator of a
click, with $P(C) = p$, and let $D$ be its delay, a real random variable independent of $C$ with
distribution function $F$. For an age $a$, let $O_a$ be the event that $C$ holds and $D \le a$. Then

1. $P(O_a) = p F(a)$;
2. if $p F(a) < 1$, the conditional probability of $C$ given that $O_a$ fails (Mathlib's conditional
   measure) is $p (1 - F(a))/(1 - p F(a))$.

Source: O. Chapelle, *Modeling Delayed Feedback in Display Advertising*, ACM SIGKDD International
Conference on Knowledge Discovery and Data Mining (KDD), 2014, in substance for exponential delays;
derived here for every distribution function, with its proof. -/
theorem recorded_rate {C : Ω → Bool} {D : Ω → ℝ} (hC : Measurable C) (hD : Measurable D)
    (hind : IndepFun C D μ) {p : ℝ} (hp : μ.real {ω | C ω = true} = p) (a : ℝ) :
    μ.real {ω | C ω = true ∧ D ω ≤ a} = p * cdf (μ.map D) a ∧
    (p * cdf (μ.map D) a < 1 →
      (μ[|{ω | C ω = true ∧ D ω ≤ a}ᶜ]).real {ω | C ω = true} =
        p * (1 - cdf (μ.map D) a) / (1 - p * cdf (μ.map D) a)) := by
  have hO : μ.real {ω | C ω = true ∧ D ω ≤ a} = p * cdf (μ.map D) a := by
    have := real_conv_delay hind (measurableSet_Iic (a := a))
    simp only [mem_Iic] at this
    rw [this, hp, cdf_map_eq hD]
    rfl
  refine ⟨hO, fun hlt => ?_⟩
  have hmO : MeasurableSet {ω | C ω = true ∧ D ω ≤ a} :=
    ((hC (measurableSet_singleton true)).inter (hD measurableSet_Iic))
  -- the event of a conversion not yet recorded
  have hinter : {ω | C ω = true ∧ D ω ≤ a}ᶜ ∩ {ω | C ω = true} =
      {ω | C ω = true ∧ D ω ∈ Ioi a} := by
    ext ω
    simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_Ioi, not_and, not_le]
    tauto
  have hnot : μ.real {ω | C ω = true ∧ D ω ∈ Ioi a} = p * (1 - cdf (μ.map D) a) := by
    rw [real_conv_delay hind measurableSet_Ioi, hp, cdf_map_eq hD]
    congr 1
    have : D ⁻¹' Ioi a = {ω | D ω ≤ a}ᶜ := by ext ω; simp
    rw [this, probReal_compl_eq_one_sub (s := {ω | D ω ≤ a}) (hD measurableSet_Iic)]
  have hcompl : μ.real {ω | C ω = true ∧ D ω ≤ a}ᶜ = 1 - p * cdf (μ.map D) a := by
    rw [probReal_compl_eq_one_sub hmO, hO]
  rw [measureReal_def, cond_apply hmO.compl, hinter, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [← measureReal_def, ← measureReal_def, hcompl, hnot]
  ring

/-- **For exponential delays of rate $\lambda > 0$, independent of the conversion, and an age
uniform on $[0, W]$, $W > 0$, independent of the pair of the conversion and the delay, the recorded
rate is $p (1 - (1 - e^{-\lambda W})/(\lambda W))$.** On a probability space, let $C$ be the
conversion indicator of a click, with $P(C) = p$, let $D$ be its delay, independent of $C$, with
Mathlib's exponential law of rate $\lambda > 0$, and let $E$ be its age, independent of the pair
$(C, D)$ and uniform on $[0, W]$ with $W > 0$. Then the probability that $C$ holds and $D \le E$ is
$p (1 - (1 - e^{-\lambda W})/(\lambda W))$.

Source: O. Chapelle, *Modeling Delayed Feedback in Display Advertising*, ACM SIGKDD International
Conference on Knowledge Discovery and Data Mining (KDD), 2014, for the model with exponential
delays; derived here, with its proof. -/
theorem recorded_rate_uniform_age {C : Ω → Bool} {D E : Ω → ℝ} (hC : Measurable C)
    (hD : Measurable D) (hE : Measurable E) (hind : IndepFun C D μ)
    (hindE : IndepFun (fun ω => (C ω, D ω)) E μ) {p : ℝ} (hp : μ.real {ω | C ω = true} = p)
    {r W : ℝ} (hr : 0 < r) (hW : 0 < W) (hlaw : HasLaw D (expMeasure r) μ)
    (hU : pdf.IsUniform E (Icc 0 W) μ) :
    μ.real {ω | C ω = true ∧ D ω ≤ E ω} = p * (1 - (1 - Real.exp (-(r * W))) / (r * W)) := by
  have hp0 : 0 ≤ p := hp ▸ measureReal_nonneg
  have hCD : Measurable fun ω => (C ω, D ω) := hC.prodMk hD
  set S : Set ((Bool × ℝ) × ℝ) := {x | x.1.1 = true ∧ x.1.2 ≤ x.2} with hSdef
  have hS : MeasurableSet S :=
    (measurable_fst.fst (measurableSet_singleton true)).inter
      (measurableSet_le measurable_fst.snd measurable_snd)
  have hZ : Measurable fun ω => ((C ω, D ω), E ω) := hCD.prodMk hE
  have hpre : (fun ω => ((C ω, D ω), E ω)) ⁻¹' S = {ω | C ω = true ∧ D ω ≤ E ω} := rfl
  -- the joint law of `((C, D), E)` is a product
  have hprod : μ.map (fun ω => ((C ω, D ω), E ω)) =
      (μ.map fun ω => (C ω, D ω)).prod (μ.map E) :=
    (indepFun_iff_map_prod_eq_prod_map_map hCD.aemeasurable hE.aemeasurable).1 hindE
  -- the section at age `y` has the probability `p F(y)`
  have hsec : ∀ y, (μ.map fun ω => (C ω, D ω)) ((fun x => (x, y)) ⁻¹' S) =
      ENNReal.ofReal (p * cdf (expMeasure r) y) := by
    intro y
    have hmy : MeasurableSet ((fun x : Bool × ℝ => (x, y)) ⁻¹' S) :=
      measurable_prodMk_right hS
    rw [Measure.map_apply hCD hmy, ← ofReal_measureReal (measure_ne_top _ _)]
    congr 1
    have := (recorded_rate hC hD hind hp y).1
    rw [hlaw.map_eq] at this
    exact this
  -- the law of the age
  have hρ : μ.map E = (volume (Icc (0 : ℝ) W))⁻¹ • volume.restrict (Icc 0 W) := hU.map_eq
  have hvol : volume (Icc (0 : ℝ) W) = ENNReal.ofReal W := by
    rw [Real.volume_Icc, sub_zero]
  -- the integral of `p (1 - e^{-r y})` over `[0, W]`
  have hval : ∫ y in Icc (0 : ℝ) W, p * (1 - Real.exp (-(r * y))) =
      p * (W - (1 - Real.exp (-(r * W))) / r) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hW.le]
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) W, HasDerivAt (fun y => p * (y + Real.exp (-(r * y)) / r))
        (p * (1 - Real.exp (-(r * y)))) y := by
      intro y _
      have h1 : HasDerivAt (fun y => Real.exp (-(r * y))) (Real.exp (-(r * y)) * (-r)) y := by
        have := ((hasDerivAt_id y).const_mul r).neg.exp
        simpa using this
      have := ((hasDerivAt_id y).add (h1.div_const r)).const_mul p
      convert this using 1
      · rfl
      · field_simp
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Continuous.intervalIntegrable (by fun_prop) _ _))]
    simp only [mul_zero, neg_zero, Real.exp_zero, zero_add]
    field_simp
    ring
  have hle : 1 - Real.exp (-(r * W)) ≤ r * W := by linarith [Real.add_one_le_exp (-(r * W))]
  have hvalnn : 0 ≤ p * (W - (1 - Real.exp (-(r * W))) / r) := by
    refine mul_nonneg hp0 ?_
    rw [sub_nonneg, div_le_iff₀ hr]
    linarith
  have hlint : ∫⁻ y, ENNReal.ofReal (p * cdf (expMeasure r) y) ∂(volume.restrict (Icc 0 W)) =
      ENNReal.ofReal (p * (W - (1 - Real.exp (-(r * W))) / r)) := by
    rw [setLIntegral_congr_fun measurableSet_Icc (g := fun y =>
        ENNReal.ofReal (p * (1 - Real.exp (-(r * y))))) (fun y hy => by
          simp only [cdf_expMeasure_eq hr, ite_eq_left hy.1]),
      ← ofReal_integral_eq_lintegral_ofReal, hval]
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun y hy => ?_)
      refine mul_nonneg hp0 (sub_nonneg.2 ?_)
      exact Real.exp_le_one_iff.2 (by nlinarith [hy.1])
  rw [← hpre, ← map_measureReal_apply hZ hS, hprod, measureReal_def,
    Measure.prod_apply_symm hS]
  simp only [hsec]
  rw [hρ, lintegral_smul_measure, hlint, hvol, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hW.le, ENNReal.toReal_ofReal hvalnn]
  field_simp

/-- **For $n$ clicks of fixed ages, each converting with probability $p$ and with a delay
independent of its conversion and with distribution function $F$, the recorded rate has mean $p$
times the mean of the $F(a_k)$, and the rate corrected by $\sum_k F(a_k) > 0$ has mean $p$.** On a
probability space, let $C_k$ be the conversion indicator of click $k < n$, with $P(C_k) = p$, and
$D_k$ its delay, independent of $C_k$ and with distribution function $F$. For ages $a_k$, let $N$ be
the number of $k$ such that $C_k$ holds and $D_k \le a_k$. Then

1. the mean of $N/n$ is $p \cdot \frac1n \sum_k F(a_k)$; for $n = 0$ both sides are $0$, with Lean's
   convention $x/0 = 0$;
2. if $\sum_k F(a_k) > 0$, the mean of $N / \sum_k F(a_k)$ is $p$.

The theorem assumes no independence between different clicks.

Source: the model of O. Chapelle, *Modeling Delayed Feedback in Display Advertising*, ACM SIGKDD
International Conference on Knowledge Discovery and Data Mining (KDD), 2014; derived here, with its
proof. -/
theorem mean_recorded_count {n : ℕ} {C : Fin n → Ω → Bool} {D : Fin n → Ω → ℝ}
    (hC : ∀ k, Measurable (C k)) (hD : ∀ k, Measurable (D k)) (hind : ∀ k, IndepFun (C k) (D k) μ)
    {p : ℝ} (hp : ∀ k, μ.real {ω | C k ω = true} = p) {F : ℝ → ℝ}
    (hF : ∀ k x, cdf (μ.map (D k)) x = F x) (a : Fin n → ℝ) :
    ∫ ω, (∑ k, {ω | C k ω = true ∧ D k ω ≤ a k}.indicator (fun _ => (1 : ℝ)) ω) / n ∂μ =
      p * (∑ k, F (a k)) / n ∧
    (0 < ∑ k, F (a k) →
      ∫ ω, (∑ k, {ω | C k ω = true ∧ D k ω ≤ a k}.indicator (fun _ => (1 : ℝ)) ω) /
        ∑ k, F (a k) ∂μ = p) := by
  have hmeas : ∀ k, MeasurableSet {ω | C k ω = true ∧ D k ω ≤ a k} := fun k =>
    ((hC k) (measurableSet_singleton true)).inter ((hD k) measurableSet_Iic)
  have hO : ∀ k, μ.real {ω | C k ω = true ∧ D k ω ≤ a k} = p * F (a k) := fun k => by
    rw [(recorded_rate (hC k) (hD k) (hind k) (hp k) (a k)).1, hF]
  -- the mean of the recorded count is `p ∑ F(a k)`
  have hsum : ∫ ω, ∑ k, {ω | C k ω = true ∧ D k ω ≤ a k}.indicator (fun _ => (1 : ℝ)) ω ∂μ =
      p * ∑ k, F (a k) := by
    rw [integral_finsetSum _ fun k _ => (integrable_const (1 : ℝ)).indicator (hmeas k)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator (hmeas k), setIntegral_const, smul_eq_mul, mul_one, hO]
  refine ⟨?_, fun _ => ?_⟩
  · rw [integral_div, hsum]
  · rw [integral_div, hsum]
    field_simp

end Cslib.MachineLearning.DelayedConversions
