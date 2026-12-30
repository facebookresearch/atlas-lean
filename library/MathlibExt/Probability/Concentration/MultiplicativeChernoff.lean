/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Multiplicative Chernoff bounds for independent variables in [0, 1]

A sum $S$ of independent variables with values in $[0, 1]$ and mean at most $\mu$: how likely is
it to exceed $(1 + \delta)\mu$, a multiple of the bound on its mean? Chernoff's method answers
with bounds in $\mu$ and $\delta$ alone, whatever the number of variables, because each variable
has an exponential moment at most that of a Bernoulli variable with the same mean.

**Setting.** $Y_1, \dots, Y_m$ are independent measurable real random variables on a
probability space, with values in $[0, 1]$ almost surely, and $S = \sum_i Y_i$.

* `mgf_le_of_mem_Icc`, `integral_exp_le`: a variable, or a law, on $[0, 1]$ with mean $p$ has
  $\mathbb{E} e^{\lambda Y} \le 1 - p + p e^{\lambda}$ for every real $\lambda$.
* `mgf_sum_le`: $\mathbb{E} e^{tS} \le \exp(\mathbb{E}[S](e^t - 1))$ for every real $t$.
* `measureReal_sum_ge_le_rpow`, `rpow_le_exp_neg`, `measureReal_sum_ge_le_exp`: if
  $\mathbb{E}[S] \le \mu$, then for every $\delta \ge 0$,
  $P(S \ge (1 + \delta)\mu) \le (e^\delta/(1 + \delta)^{1+\delta})^\mu$, which is at most
  $\exp(-\delta^2\mu/(2 + \delta))$.
* `measureReal_sum_ge_le_exp_div_three`: for $0 \le \delta \le 1$ the bound is at most
  $\exp(-\delta^2\mu/3)$.
* `measureReal_sum_le_le`: if $\mathbb{E}[S] \ge \mu$, then
  $P(S \le (1 - \delta)\mu) \le \exp(-\delta^2\mu/2)$ for every $\delta \ge 0$.
* `measureReal_abs_sub_ge_le`: for $0 \le \delta \le 1$,
  $P(|S - \mathbb{E}[S]| \ge \delta \mathbb{E}[S]) \le 2 \exp(-\delta^2 \mathbb{E}[S]/3)$.

**Reading.** For independent variables in $[0, 1]$ whose sum has mean at most $10$, the sum
reaches $20$ with probability at most $(e/4)^{10} \approx 0.021$, and at most
$e^{-10/3} \approx 0.036$ by the simpler form; if the mean is at least $10$, the sum falls to $5$
with probability at most $e^{-5/4} \approx 0.29$ (tests).

## References

* M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomization and Probabilistic
  Techniques in Algorithms and Data Analysis*, 2nd ed., Cambridge University Press, 2017.
* N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley, 2016.
* H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum of
  observations*, Annals of Mathematical Statistics 23 (1952).
* O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
  confidence bounds for optimal sequential allocation*, The Annals of Statistics 41 (2013).
-/

@[expose] public section

namespace MathlibExt.Probability.Concentration.MultiplicativeChernoff

open MeasureTheory ProbabilityTheory Real
open scoped unitInterval

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### The moment-generating function below the Bernoulli one -/

/-- **For a random variable with values in [0, 1] almost surely and mean p, the
moment-generating function is at most that of the Bernoulli law of parameter p.** For every real
$\lambda$, $\mathbb{E} e^{\lambda Y} \le 1 - p + p e^{\lambda}$: on $[0, 1]$ the exponential lies
below its chord, $e^{\lambda y} \le 1 - y + y e^{\lambda}$.

Source: in substance, O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz,
*Kullback–Leibler upper confidence bounds for optimal sequential allocation*, The Annals of
Statistics 41 (2013), Lemma 1, which attributes it to Hoeffding (1963). -/
theorem mgf_le_of_mem_Icc {X : Ω → ℝ} (hX : AEMeasurable X P)
    (h01 : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1) (l : ℝ) :
    mgf X P l ≤ 1 - ∫ ω, X ω ∂P + (∫ ω, X ω ∂P) * exp l := by
  have hint : Integrable X P := Integrable.of_mem_Icc 0 1 hX h01
  have he : Integrable (fun ω => exp (l * X ω)) P := by
    refine Integrable.of_bound (by fun_prop) (exp |l|) ?_
    filter_upwards [h01] with ω hω
    rw [norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    calc l * X ω ≤ |l * X ω| := le_abs_self _
      _ = |l| * X ω := by rw [abs_mul, abs_of_nonneg hω.1]
      _ ≤ |l| * 1 := mul_le_mul_of_nonneg_left hω.2 (abs_nonneg l)
      _ = |l| := mul_one _
  have h1 : Integrable (fun ω => 1 - X ω) P := (integrable_const 1).sub hint
  calc mgf X P l = ∫ ω, exp (l * X ω) ∂P := rfl
    _ ≤ ∫ ω, (1 - X ω + X ω * exp l) ∂P := by
      refine integral_mono_ae he (h1.add (hint.mul_const _)) ?_
      filter_upwards [h01] with ω hω
      have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ l) (sub_nonneg.2 hω.2) hω.1
        (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
      rw [mul_comm l]
      exact h
    _ = _ := by
      rw [integral_add h1 (hint.mul_const _), integral_sub (integrable_const 1) hint,
        integral_mul_const, integral_const, probReal_univ, one_smul]

/-- **For a probability measure ν on [0, 1] with mean μ, the integral of e^(λx) is at most
1 − μ + μe^λ for every real λ.** The right side is the moment-generating function at $\lambda$ of
the Bernoulli law with parameter $\mu = \int x \, d\nu(x)$.

Source: in substance, O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz,
*Kullback–Leibler upper confidence bounds for optimal sequential allocation*, The Annals of
Statistics 41 (2013), Lemma 1, which attributes it to Hoeffding (1963). -/
theorem integral_exp_le (ν : Measure I) [IsProbabilityMeasure ν] (l : ℝ) :
    ∫ x, exp (l * x) ∂ν ≤ 1 - ∫ x, (x : ℝ) ∂ν + (∫ x, (x : ℝ) ∂ν) * exp l :=
  mgf_le_of_mem_Icc (X := fun x : I => (x : ℝ)) measurable_subtype_coe.aemeasurable
    (Filter.Eventually.of_forall fun x => x.2) l

/-! ### The moment-generating function of the sum -/

variable {m : ℕ} {Y : Fin m → Ω → ℝ}

/-- **For independent variables with values in [0, 1], the moment-generating function of their
sum S at every real t is at most exp(E[S](e^t − 1)).**
Let $Y_1, \dots, Y_m$ be independent measurable real random variables on a probability space,
with values in $[0, 1]$ almost surely, and $S = \sum_i Y_i$. Then
$\mathbb{E} e^{tS} \le \exp(\mathbb{E}[S](e^t - 1))$ for every real $t$.

Source: in substance, M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomization
and Probabilistic Techniques in Algorithms and Data Analysis*, 2nd ed., Cambridge University
Press, 2017; N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley, 2016;
H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum of
observations*, Annals of Mathematical Statistics 23 (1952). -/
theorem mgf_sum_le (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf (fun ω => ∑ i, Y i ω) P t ≤ exp ((∫ ω, ∑ i, Y i ω ∂P) * (exp t - 1)) := by
  have hint : ∀ i, Integrable (Y i) P := fun i =>
    Integrable.of_mem_Icc 0 1 (hY i).aemeasurable (h01 i)
  have hfun : (fun ω => ∑ i, Y i ω) = ∑ i, Y i := by ext ω; simp
  rw [integral_finsetSum _ fun i _ => hint i, hfun, hind.mgf_sum hY, Finset.sum_mul, exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ => ?_
  refine (mgf_le_of_mem_Icc (hY i).aemeasurable (h01 i) t).trans ?_
  have := add_one_le_exp ((∫ ω, Y i ω ∂P) * (exp t - 1))
  linarith

/-! ### The upper tail -/

-- The sum has finite exponential moments: it lies in `[0, m]` almost surely.
private lemma integrable_exp_mul_sum (hY : ∀ i, Measurable (Y i))
    (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun ω => exp (t * ∑ i, Y i ω)) P := by
  have hall := ae_all_iff.2 h01
  refine Integrable.of_bound
    ((measurable_const.mul (Finset.measurable_sum _ fun i _ => hY i)).exp.aestronglyMeasurable)
    (exp (|t| * m)) ?_
  filter_upwards [hall] with ω hω
  rw [norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
  have h0 : 0 ≤ ∑ i, Y i ω := Finset.sum_nonneg fun i _ => (hω i).1
  have h1 : ∑ i, Y i ω ≤ m := by
    calc ∑ i, Y i ω ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hω i).2
      _ = m := by simp
  calc t * ∑ i, Y i ω ≤ |t * ∑ i, Y i ω| := le_abs_self _
    _ = |t| * ∑ i, Y i ω := by rw [abs_mul, abs_of_nonneg h0]
    _ ≤ |t| * m := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)

-- The mean of the sum is nonnegative.
omit [IsProbabilityMeasure P] in
private lemma integral_sum_nonneg (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∫ ω, ∑ i, Y i ω ∂P := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_all_iff.2 h01] with ω hω
  exact Finset.sum_nonneg fun i _ => (hω i).1

-- `(e^δ / (1 + δ)^(1 + δ))^μ = exp (μ (δ - (1 + δ) log (1 + δ)))`.
private lemma rpow_eq_exp {δ μ : ℝ} (hδ : 0 ≤ δ) :
    (exp δ / (1 + δ) ^ (1 + δ)) ^ μ = exp (μ * (δ - (1 + δ) * log (1 + δ))) := by
  have h1 : 0 < 1 + δ := by linarith
  rw [rpow_def_of_pos (div_pos (exp_pos _) (rpow_pos_of_pos h1 _)),
    log_div (exp_pos _).ne' (rpow_pos_of_pos h1 _).ne', log_exp, log_rpow h1, mul_comm]

/-- **For independent variables with values in [0, 1] whose sum S has mean at most μ, and δ ≥ 0,
P(S ≥ (1 + δ)μ) ≤ (e^δ/(1 + δ)^(1+δ))^μ.**
Let $Y_1, \dots, Y_m$ be independent measurable real random variables on a probability space,
with values in $[0, 1]$ almost surely, and $S = \sum_i Y_i$. If
$\mathbb{E}[S] \le \mu$ and $\delta \ge 0$, then
$P(S \ge (1 + \delta)\mu) \le (e^\delta/(1 + \delta)^{1+\delta})^\mu$, a real power: Chernoff's
bound at $t = \log(1 + \delta)$.

Source: in substance, M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomization
and Probabilistic Techniques in Algorithms and Data Analysis*, 2nd ed., Cambridge University
Press, 2017; N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley, 2016;
H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum of
observations*, Annals of Mathematical Statistics 23 (1952). -/
theorem measureReal_sum_ge_le_rpow (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) {μ δ : ℝ}
    (hμ : ∫ ω, ∑ i, Y i ω ∂P ≤ μ) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * μ ≤ ∑ i, Y i ω} ≤ (exp δ / (1 + δ) ^ (1 + δ)) ^ μ := by
  set t := log (1 + δ) with ht_def
  have ht : 0 ≤ t := log_nonneg (by linarith)
  have het : exp t - 1 = δ := by rw [ht_def, exp_log (by linarith)]; ring
  have h := measure_ge_le_exp_mul_mgf (X := fun ω => ∑ i, Y i ω) ((1 + δ) * μ) ht
    (integrable_exp_mul_sum hY h01 t)
  refine h.trans ?_
  have hm := mgf_sum_le hY hind h01 t
  rw [het] at hm
  have hE : (∫ ω, ∑ i, Y i ω ∂P) * δ ≤ μ * δ := mul_le_mul_of_nonneg_right hμ hδ
  rw [rpow_eq_exp hδ]
  calc exp (-t * ((1 + δ) * μ)) * mgf (fun ω => ∑ i, Y i ω) P t
      ≤ exp (-t * ((1 + δ) * μ)) * exp ((∫ ω, ∑ i, Y i ω ∂P) * δ) :=
        mul_le_mul_of_nonneg_left hm (exp_pos _).le
    _ ≤ exp (μ * (δ - (1 + δ) * t)) := by
        rw [← exp_add, exp_le_exp]
        nlinarith

/-- **For δ ≥ 0 and μ ≥ 0, (e^δ/(1 + δ)^(1+δ))^μ ≤ exp(−δ²μ/(2 + δ)).** This follows from
$\log(1 + \delta) \ge 2\delta/(2 + \delta)$.

Source: in substance, M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomization
and Probabilistic Techniques in Algorithms and Data Analysis*, 2nd ed., Cambridge University
Press, 2017; N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley, 2016;
H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum of
observations*, Annals of Mathematical Statistics 23 (1952). -/
theorem rpow_le_exp_neg {δ μ : ℝ} (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) :
    (exp δ / (1 + δ) ^ (1 + δ)) ^ μ ≤ exp (-(δ ^ 2 * μ / (2 + δ))) := by
  rw [rpow_eq_exp hδ, exp_le_exp]
  have hl := le_log_one_add_of_nonneg hδ
  have h2 : (1 + δ) * (2 * δ / (δ + 2)) ≤ (1 + δ) * log (1 + δ) :=
    mul_le_mul_of_nonneg_left hl (by linarith)
  have h3 : δ - (1 + δ) * (2 * δ / (δ + 2)) = -(δ ^ 2 / (2 + δ)) := by
    field_simp
    ring
  have h4 : δ - (1 + δ) * log (1 + δ) ≤ -(δ ^ 2 / (2 + δ)) := by linarith
  calc μ * (δ - (1 + δ) * log (1 + δ)) ≤ μ * -(δ ^ 2 / (2 + δ)) :=
        mul_le_mul_of_nonneg_left h4 hμ
    _ = -(δ ^ 2 * μ / (2 + δ)) := by ring

/-- **For independent variables with values in [0, 1] whose sum S has mean at most μ, and δ ≥ 0,
P(S ≥ (1 + δ)μ) ≤ exp(−δ²μ/(2 + δ)).** This is the bound $(e^\delta/(1 + \delta)^{1 + \delta})^\mu$
combined with the inequality
$(e^\delta/(1 + \delta)^{1 + \delta})^\mu \le e^{-\delta^2 \mu/(2 + \delta)}$ for $\mu \ge 0$;
$\mu \ge 0$ follows from $\mathbb{E}[S] \ge 0$.

Source: in substance, M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomization
and Probabilistic Techniques in Algorithms and Data Analysis*, 2nd ed., Cambridge University
Press, 2017; N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley, 2016;
H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum of
observations*, Annals of Mathematical Statistics 23 (1952). -/
theorem measureReal_sum_ge_le_exp (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) {μ δ : ℝ}
    (hμ : ∫ ω, ∑ i, Y i ω ∂P ≤ μ) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * μ ≤ ∑ i, Y i ω} ≤ exp (-(δ ^ 2 * μ / (2 + δ))) :=
  (measureReal_sum_ge_le_rpow hY hind h01 hμ hδ).trans
    (rpow_le_exp_neg hδ ((integral_sum_nonneg h01).trans hμ))

/-- **For independent variables with values in [0, 1] whose sum S has mean at most μ, and
0 ≤ δ ≤ 1, P(S ≥ (1 + δ)μ) ≤ exp(−δ²μ/3).** For $\delta \le 1$, $2 + \delta \le 3$.

Source: in substance, M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomization
and Probabilistic Techniques in Algorithms and Data Analysis*, 2nd ed., Cambridge University
Press, 2017; N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley, 2016;
H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum of
observations*, Annals of Mathematical Statistics 23 (1952). -/
theorem measureReal_sum_ge_le_exp_div_three (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P) (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) {μ δ : ℝ}
    (hμ : ∫ ω, ∑ i, Y i ω ∂P ≤ μ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * μ ≤ ∑ i, Y i ω} ≤ exp (-(δ ^ 2 * μ / 3)) := by
  refine (measureReal_sum_ge_le_exp hY hind h01 hμ hδ0).trans ?_
  have hμ0 : 0 ≤ μ := (integral_sum_nonneg h01).trans hμ
  rw [exp_le_exp, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-! ### The lower tail -/

-- `e^(-δ) ≤ 1 - δ + δ²/2` for `δ ≥ 0`, from `e^δ ≥ 1 + δ + δ²/2 + δ³/6`.
private lemma exp_neg_le {δ : ℝ} (hδ : 0 ≤ δ) : exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
  have hc : 1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 ≤ exp δ := by
    have := sum_le_exp_of_nonneg hδ 4
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial, pow_one] at this
    norm_num at this
    linarith
  have hpos : 0 < 1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 := by positivity
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by nlinarith)]
  refine le_trans ?_ hc
  rw [inv_le_iff_one_le_mul₀' (by nlinarith)]
  nlinarith [pow_nonneg hδ 3, pow_nonneg hδ 4, pow_nonneg hδ 5]

/-- **For independent variables with values in [0, 1] whose sum S has mean at least μ, and δ ≥ 0,
P(S ≤ (1 − δ)μ) ≤ exp(−δ²μ/2).**
Let $Y_1, \dots, Y_m$ be independent measurable real random variables on a probability space,
with values in $[0, 1]$ almost surely, and $S = \sum_i Y_i$. If $\mu \le \mathbb{E}[S]$ and
$\delta \ge 0$, Chernoff's bound for $-S$ at $t = \delta$ and
$e^{-\delta} \le 1 - \delta + \delta^2/2$ give $P(S \le (1 - \delta)\mu) \le \exp(-\delta^2\mu/2)$;
for $\mu \le 0$ the bound is at least $1$.

Source: in substance, M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomization
and Probabilistic Techniques in Algorithms and Data Analysis*, 2nd ed., Cambridge University
Press, 2017; N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley, 2016;
H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum of
observations*, Annals of Mathematical Statistics 23 (1952). -/
theorem measureReal_sum_le_le (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) {μ δ : ℝ}
    (hμ : μ ≤ ∫ ω, ∑ i, Y i ω ∂P) (hδ : 0 ≤ δ) :
    P.real {ω | ∑ i, Y i ω ≤ (1 - δ) * μ} ≤ exp (-(δ ^ 2 * μ / 2)) := by
  rcases le_or_gt μ 0 with hμ0 | hμ0
  · refine measureReal_le_one.trans ?_
    rw [one_le_exp_iff]
    have : δ ^ 2 * μ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hμ0
    linarith
  have hset : {ω | ∑ i, Y i ω ≤ (1 - δ) * μ} =
      {ω | -((1 - δ) * μ) ≤ (fun ω => -∑ i, Y i ω) ω} := by
    ext ω
    simp
  have hint : Integrable (fun ω => exp (δ * (fun ω => -∑ i, Y i ω) ω)) P := by
    have := integrable_exp_mul_sum hY h01 (-δ)
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    ring_nf
  have h := measure_ge_le_exp_mul_mgf (-((1 - δ) * μ)) hδ hint
  rw [hset]
  refine h.trans ?_
  have hmgf : mgf (fun ω => -∑ i, Y i ω) P δ = mgf (fun ω => ∑ i, Y i ω) P (-δ) := by
    simp only [mgf]
    congr 1
    ext ω
    ring_nf
  rw [hmgf]
  have hm := mgf_sum_le hY hind h01 (-δ)
  have hneg : exp (-δ) - 1 ≤ 0 := by
    have := exp_le_one_iff.2 (neg_nonpos.2 hδ)
    linarith
  have hE : (∫ ω, ∑ i, Y i ω ∂P) * (exp (-δ) - 1) ≤ μ * (exp (-δ) - 1) :=
    mul_le_mul_of_nonpos_right hμ hneg
  have hq := mul_le_mul_of_nonneg_left (exp_neg_le hδ) hμ0.le
  calc exp (-δ * -((1 - δ) * μ)) * mgf (fun ω => ∑ i, Y i ω) P (-δ)
      ≤ exp (-δ * -((1 - δ) * μ)) * exp ((∫ ω, ∑ i, Y i ω ∂P) * (exp (-δ) - 1)) :=
        mul_le_mul_of_nonneg_left hm (exp_pos _).le
    _ ≤ exp (-(δ ^ 2 * μ / 2)) := by
        rw [← exp_add, exp_le_exp]
        nlinarith

/-! ### Both tails -/

/-- **For independent variables with values in [0, 1] and 0 ≤ δ ≤ 1, their sum S deviates from
its mean by δE[S] with probability at most 2exp(−δ²E[S]/3).** The union of the two tails at
$\mu = \mathbb{E}[S]$, with $\exp(-\delta^2\mu/2) \le \exp(-\delta^2\mu/3)$.

Source: in substance, M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomization
and Probabilistic Techniques in Algorithms and Data Analysis*, 2nd ed., Cambridge University
Press, 2017; N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley, 2016;
H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum of
observations*, Annals of Mathematical Statistics 23 (1952). -/
theorem measureReal_abs_sub_ge_le (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | δ * ∫ ω, ∑ i, Y i ω ∂P ≤ |∑ i, Y i ω - ∫ ω, ∑ i, Y i ω ∂P|} ≤
      2 * exp (-(δ ^ 2 * (∫ ω, ∑ i, Y i ω ∂P) / 3)) := by
  set E := ∫ ω, ∑ i, Y i ω ∂P with hE
  have hE0 : 0 ≤ E := integral_sum_nonneg h01
  have hsub : {ω | δ * E ≤ |∑ i, Y i ω - E|} ⊆
      {ω | (1 + δ) * E ≤ ∑ i, Y i ω} ∪ {ω | ∑ i, Y i ω ≤ (1 - δ) * E} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rcases le_abs'.1 hω with h | h
    · right
      simp only [Set.mem_ofPred_eq]
      linarith
    · left
      simp only [Set.mem_ofPred_eq]
      linarith
  have hup := measureReal_sum_ge_le_exp_div_three hY hind h01 le_rfl hδ0 hδ1
  have hlo := measureReal_sum_le_le hY hind h01 le_rfl hδ0
  have hlo' : exp (-(δ ^ 2 * E / 2)) ≤ exp (-(δ ^ 2 * E / 3)) := by
    rw [exp_le_exp, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  calc P.real {ω | δ * E ≤ |∑ i, Y i ω - E|}
      ≤ P.real ({ω | (1 + δ) * E ≤ ∑ i, Y i ω} ∪ {ω | ∑ i, Y i ω ≤ (1 - δ) * E}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | (1 + δ) * E ≤ ∑ i, Y i ω} + P.real {ω | ∑ i, Y i ω ≤ (1 - δ) * E} :=
        measureReal_union_le _ _
    _ ≤ 2 * exp (-(δ ^ 2 * E / 3)) := by linarith

end MathlibExt.Probability.Concentration.MultiplicativeChernoff
