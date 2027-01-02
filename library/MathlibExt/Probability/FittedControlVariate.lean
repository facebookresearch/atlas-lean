/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ControlVariate
public import MathlibExt.Probability.FiniteProbability
import MathlibExt.Probability.MonteCarloRate
import MathlibExt.Probability.Distributions.BetaBinomialSampleRank
import MathlibExt.Probability.Distributions.CochranIndependence
import Mathlib.Probability.Independence.Integration

/-!
# Control variates with a coefficient fitted on the same runs

A control variate corrects the mean $\bar Y$ of the outputs $Y_i = g(X_i)$ of $n$ runs by the error
$\bar X - \mu$ of the mean of the inputs, whose mean $\mu$ is known:
$\hat\theta = \bar Y - \hat b (\bar X - \mu)$. The best coefficient is unknown, so $\hat b$ is the
least-squares slope of the $Y_i$ on the $X_i$, fitted on the same runs, and $\hat\theta$ is the
value at $\mu$ of the least-squares line. The same runs give the slope and the mean that it
corrects. How biased is the estimate, exactly?

* `integral_fitted_two`: for $n = 2$ independent draws from a law without atoms with a finite second
  moment and a cubic polynomial $g$, the least-squares line is the chord through the two points, and
  the mean of $\hat\theta$ is $g(\mu)$.
* `integral_fitted_quadratic`: for $n \ge 2$ independent draws from a law without atoms with a
  finite second moment and variance $\sigma^2$, and $g(y) = c_0 + c_1 y + c_2 y^2$, the term
  $(T_3/S)(\bar X - \mu)$ is integrable and the mean of $\hat\theta$ is
  $E g(X) - c_2 (2\sigma^2/n + E[(T_3/S)(\bar X - \mu)])$, where $S = \sum_i (X_i - \bar X)^2$ and
  $T_3 = \sum_i (X_i - \bar X)^3$.
* `integral_fitted_gaussian`: for $n \ge 2$ independent Gaussian draws of mean $\mu$ and variance
  $v > 0$, and the same $g$, the mean of $\hat\theta$ is $E g(X) - 2 c_2 v / n$.

**Reading.** For $n \ge 2$ independent Gaussian inputs of variance $v > 0$, the estimate with a
fitted coefficient is biased exactly when $c_2 \ne 0$; for $Y = X^2$ its mean is
$\mu^2 + (n - 2) v / n$ instead of $\mu^2 + v$. For two runs from a law without atoms with a finite
second moment and a cubic $g$, the mean of the estimate is $g(\mu)$, the value at the mean, and not
in general the mean of $g(X)$.

## References

* S. S. Lavenberg and P. D. Welch, *A perspective on the use of control variables to increase the
  efficiency of Monte Carlo simulations*, Management Science 27 (1981).
* W. G. Cochran, *Sampling Techniques*, 3rd ed., Wiley (1977).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.FiniteProbability

namespace MathlibExt.Probability.ControlVariate

variable {n : ℕ}

-- For a quadratic g and a sample with positive spread, the fitted estimate is the value at the
-- known mean plus the second-order terms.
private lemma fitted_quadratic_eq (hn : n ≠ 0) (c₀ c₁ c₂ m : ℝ) (g : ℝ → ℝ)
    (hg : ∀ y, g y = c₀ + c₁ * y + c₂ * y ^ 2) (x : Fin n → ℝ) (hS : sxy x x ≠ 0) :
    adjusted (fun x : Fin n → ℝ => sampleMean (g ∘ x)) sampleMean m (olsSlope x (g ∘ x)) x =
      c₀ + c₁ * m + c₂ * sampleMean (fun i => x i ^ 2) -
        2 * c₂ * (sampleMean x * (sampleMean x - m)) -
        c₂ * ((∑ i, (x i - sampleMean x) ^ 3) / sxy x x * (sampleMean x - m)) := by
  set a := sampleMean x with ha
  have h0 := sum_sub_sampleMean x
  rw [← ha] at h0
  have hcard : (Fintype.card (Fin n) : ℝ) ≠ 0 := by simpa using hn
  have hmeang : sampleMean (g ∘ x) = c₀ + c₁ * a + c₂ * sampleMean (fun i => x i ^ 2) := by
    simp only [sampleMean_eq_sum_div, Function.comp_apply, hg, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ha]
    field_simp
  have hsxy : sxy x (g ∘ x) = c₁ * sxy x x + c₂ * ((∑ i, (x i - a) ^ 3) + 2 * a * sxy x x) := by
    have e1 : sxy x (g ∘ x) = ∑ i, (x i - a) * g (x i) := by
      rw [sxy_eq_sum_sub_mul, ← ha]
      rfl
    have e2 : sxy x x = ∑ i, (x i - a) ^ 2 := by rw [sxy_self_eq, ← ha]
    rw [e1, e2]
    have : ∀ i, (x i - a) * g (x i) = c₀ * (x i - a) + c₁ * (x i - a) ^ 2 +
        c₂ * ((x i - a) ^ 3 + 2 * a * (x i - a) ^ 2) + (c₁ * a + c₂ * a ^ 2) * (x i - a) := by
      intro i
      rw [hg]
      ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h0]
    ring
  simp only [adjusted, olsSlope, hmeang, hsxy, ← ha]
  field_simp
  ring

-- For two distinct draws and a cubic g, the fitted estimate is a polynomial in the two draws.
private lemma fitted_two_eq (c₀ c₁ c₂ c₃ m : ℝ) (g : ℝ → ℝ)
    (hg : ∀ y, g y = c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3) (x : Fin 2 → ℝ) (hx : x 0 ≠ x 1) :
    adjusted (fun x : Fin 2 → ℝ => sampleMean (g ∘ x)) sampleMean m (olsSlope x (g ∘ x)) x =
      c₀ + m * c₁ + m * c₂ * (x 0 + x 1) + m * c₃ * (x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2) -
        c₂ * (x 0 * x 1) - c₃ * (x 0 ^ 2 * x 1 + x 0 * x 1 ^ 2) := by
  have hd : x 0 - x 1 ≠ 0 := sub_ne_zero.2 hx
  have hmean : ∀ y : Fin 2 → ℝ, sampleMean y = (y 0 + y 1) / 2 := fun y => by
    simp [sampleMean_eq_sum_div, Fin.sum_univ_two]
  have hS : sxy x x = (x 0 - x 1) ^ 2 / 2 := by
    simp only [sxy, Fin.sum_univ_two, hmean]
    ring
  have hxy : sxy x (g ∘ x) = (x 0 - x 1) * (g (x 0) - g (x 1)) / 2 := by
    simp only [sxy, Fin.sum_univ_two, hmean, Function.comp_apply]
    ring
  simp only [adjusted, olsSlope, hS, hxy, hmean, Function.comp_apply, hg]
  field_simp
  ring

-- A product of a function of the first draw and a function of the second draw is integrable,
-- with the product of the two integrals as integral.
private lemma integral_two_mul {ν : Measure ℝ} [IsProbabilityMeasure ν] {f₀ f₁ : ℝ → ℝ}
    (h₀ : Integrable f₀ ν) (h₁ : Integrable f₁ ν) :
    Integrable (fun x : Fin 2 → ℝ => f₀ (x 0) * f₁ (x 1)) (Measure.pi fun _ => ν) ∧
      ∫ x : Fin 2 → ℝ, f₀ (x 0) * f₁ (x 1) ∂(Measure.pi fun _ => ν) =
        (∫ y, f₀ y ∂ν) * ∫ y, f₁ y ∂ν := by
  have e : (fun x : Fin 2 → ℝ => f₀ (x 0) * f₁ (x 1)) = fun x => ∏ i, ![f₀, f₁] i (x i) := by
    funext x
    simp [Fin.prod_univ_two]
  refine ⟨?_, ?_⟩
  · rw [e]
    exact Integrable.fintype_prod fun i => by fin_cases i <;> simpa
  · rw [e, integral_fintype_prod_eq_prod]
    simp [Fin.prod_univ_two]

-- Two independent draws from a law without atoms are almost surely distinct.
private lemma ae_ne_pi {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hn : 2 ≤ n) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ := by
  filter_upwards [Distributions.BetaBinomialSampleRank.ae_injective_pi (ι := Fin n) ν]
    with x hx
  exact fun h => absurd (hx h) (by simp [Fin.ext_iff])

/-- **For two independent draws from a law without atoms with a finite second moment and a cubic
polynomial $g$, the control-variate estimate with the least-squares coefficient fitted on the two
draws has mean $g(\mu)$, where $\mu$ is the mean of the law.** Let $\nu$ be a probability law on
$\mathbb{R}$ without atoms, with a finite second moment and mean $\mu$, let
$g(y) = c_0 + c_1 y + c_2 y^2 + c_3 y^3$, and let $X_1, X_2$ be independent draws from $\nu$. Let
$\hat b$ be the least-squares slope of $g(X_1), g(X_2)$ on $X_1, X_2$, and
$\hat\theta = \bar Y - \hat b(\bar X - \mu)$ with $\bar Y = (g(X_1) + g(X_2))/2$ and
$\bar X = (X_1 + X_2)/2$. When $X_1 \ne X_2$, $\hat\theta$ is the value at $\mu$ of the chord of $g$
through the two points. Then $E\hat\theta = g(\mu)$.

Source: in substance, that a coefficient fitted on the same runs makes the estimate biased is in
S. S. Lavenberg and P. D. Welch, *A perspective on the use of control variables to increase the
efficiency of Monte Carlo simulations*, Management Science 27 (1981). Derived here: this exact
value, with its proof. -/
theorem integral_fitted_two {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (h2 : MemLp id 2 ν) {m : ℝ} (hm : ∫ y, y ∂ν = m) (c₀ c₁ c₂ c₃ : ℝ) (g : ℝ → ℝ)
    (hg : ∀ y, g y = c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3) :
    ∫ x, adjusted (fun x : Fin 2 → ℝ => sampleMean (g ∘ x)) sampleMean m (olsSlope x (g ∘ x)) x
      ∂(Measure.pi fun _ => ν) = g m := by
  have h1 : Integrable (fun y : ℝ => y) ν := h2.integrable one_le_two
  have hsq : Integrable (fun y : ℝ => y ^ 2) ν := h2.integrable_sq
  have hc : Integrable (fun _ : ℝ => (1 : ℝ)) ν := integrable_const 1
  set F : Fin 9 → ℝ → ℝ := ![fun _ => 1, fun y => y, fun _ => 1, fun y => y ^ 2, fun y => y,
    fun _ => 1, fun y => y, fun y => y ^ 2, fun y => y] with hF
  set G : Fin 9 → ℝ → ℝ := ![fun _ => 1, fun _ => 1, fun y => y, fun _ => 1, fun y => y,
    fun y => y ^ 2, fun y => y, fun y => y, fun y => y ^ 2] with hG
  set a : Fin 9 → ℝ := ![c₀ + m * c₁, m * c₂, m * c₂, m * c₃, m * c₃, m * c₃, -c₂, -c₃, -c₃]
    with ha
  have hFi : ∀ k, Integrable (F k) ν := fun k => by fin_cases k <;> assumption
  have hGi : ∀ k, Integrable (G k) ν := fun k => by fin_cases k <;> assumption
  have hae : (fun x => adjusted (fun x : Fin 2 → ℝ => sampleMean (g ∘ x)) sampleMean m
      (olsSlope x (g ∘ x)) x) =ᵐ[Measure.pi fun _ => ν]
      fun x => ∑ k, a k * (F k (x 0) * G k (x 1)) := by
    filter_upwards [ae_ne_pi (n := 2) (ν := ν) le_rfl] with x hx
    rw [fitted_two_eq c₀ c₁ c₂ c₃ m g hg x hx]
    simp [Fin.sum_univ_succ, ha, hF, hG]
    ring
  rw [integral_congr_ae hae, integral_finsetSum _ fun k _ =>
    ((integral_two_mul (hFi k) (hGi k)).1.const_mul (a k))]
  simp only [integral_const_mul, fun k => (integral_two_mul (hFi k) (hGi k)).2]
  simp [Fin.sum_univ_succ, ha, hF, hG, hm, hg]
  ring

-- The third-moment correction is at most a sum of squares.
private lemma abs_correction_le (m : ℝ) (x : Fin n → ℝ) :
    |(∑ i, (x i - sampleMean x) ^ 3) / sxy x x * (sampleMean x - m)| ≤
      ∑ i, (x i - sampleMean x) ^ 2 + n * (sampleMean x - m) ^ 2 := by
  set d := fun i => x i - sampleMean x with hd
  have hS : sxy x x = ∑ i, d i ^ 2 := sxy_self_eq x
  have hT : |∑ i, d i ^ 3| ≤ (∑ j, |d j|) * ∑ i, d i ^ 2 := by
    calc |∑ i, d i ^ 3| ≤ ∑ i, |d i ^ 3| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (∑ j, |d j|) * d i ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [abs_pow, pow_succ, mul_comm, ← sq_abs (d i)]
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ => abs_nonneg (d j)) (Finset.mem_univ i))
            (sq_nonneg _)
      _ = (∑ j, |d j|) * ∑ i, d i ^ 2 := by rw [Finset.mul_sum]
  have hq : |(∑ i, d i ^ 3) / sxy x x| ≤ ∑ j, |d j| := by
    rcases (sxy_self_nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero, abs_zero]
      positivity
    · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, hS]
      exact hT
  calc |(∑ i, d i ^ 3) / sxy x x * (sampleMean x - m)|
      = |(∑ i, d i ^ 3) / sxy x x| * |sampleMean x - m| := abs_mul _ _
    _ ≤ (∑ j, |d j|) * |sampleMean x - m| := mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    _ = ∑ j, |d j| * |sampleMean x - m| := Finset.sum_mul _ _ _
    _ ≤ ∑ j, (d j ^ 2 + (sampleMean x - m) ^ 2) := Finset.sum_le_sum fun j _ => by
        nlinarith [abs_nonneg (d j), abs_nonneg (sampleMean x - m), sq_abs (d j),
          sq_abs (sampleMean x - m), sq_nonneg (|d j| - |sampleMean x - m|)]
    _ = ∑ i, d i ^ 2 + n * (sampleMean x - m) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- **For $n \ge 2$ independent draws from a law without atoms with a finite second moment and
$g(y) = c_0 + c_1 y + c_2 y^2$, the control-variate estimate with the least-squares coefficient
fitted on the same draws has mean $E g(X) - c_2(2\sigma^2/n + E[(T_3/S)(\bar X - \mu)])$, where the
last term is integrable.** Let $\nu$ be a probability law on $\mathbb{R}$ without atoms, with a
finite second moment, mean $\mu$ and variance $\sigma^2$, let $g(y) = c_0 + c_1 y + c_2 y^2$, and
let $X_1, \dots, X_n$, with $n \ge 2$, be independent draws from $\nu$. Let $\bar X$ and $\bar Y$ be
the means of the $X_i$ and of the $g(X_i)$, $\hat b$ the least-squares slope of the $g(X_i)$ on the
$X_i$, $\hat\theta = \bar Y - \hat b(\bar X - \mu)$, $S = \sum_i (X_i - \bar X)^2$ and
$T_3 = \sum_i (X_i - \bar X)^3$, with $T_3/S = 0$ when $S = 0$. Then:

1. $(T_3/S)(\bar X - \mu)$ is integrable;
2. $E\hat\theta = E g(X) - c_2 (2\sigma^2/n + E[(T_3/S)(\bar X - \mu)])$.

Source: in substance, that a coefficient fitted on the same runs makes the estimate biased, by a
term of order $1/n$, is in S. S. Lavenberg and P. D. Welch, *A perspective on the use of control
variables to increase the efficiency of Monte Carlo simulations*, Management Science 27 (1981); in
substance, the leading term of order $1/n$ of the bias of the regression estimator of a mean is in
W. G. Cochran, *Sampling Techniques*, 3rd ed., Wiley (1977). Derived here: this exact value and item
1, with their proofs. -/
theorem integral_fitted_quadratic {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (h2 : MemLp id 2 ν) {m : ℝ} (hm : ∫ y, y ∂ν = m) (hn : 2 ≤ n) (c₀ c₁ c₂ : ℝ) (g : ℝ → ℝ)
    (hg : ∀ y, g y = c₀ + c₁ * y + c₂ * y ^ 2) :
    Integrable (fun x : Fin n → ℝ =>
        (∑ i, (x i - sampleMean x) ^ 3) / sxy x x * (sampleMean x - m))
      (Measure.pi fun _ => ν) ∧
    ∫ x, adjusted (fun x : Fin n → ℝ => sampleMean (g ∘ x)) sampleMean m (olsSlope x (g ∘ x)) x
        ∂(Measure.pi fun _ => ν) =
      ∫ y, g y ∂ν - c₂ * (2 * Var[id; ν] / n + ∫ x : Fin n → ℝ,
        (∑ i, (x i - sampleMean x) ^ 3) / sxy x x * (sampleMean x - m)
          ∂(Measure.pi fun _ => ν)) := by
  set P := Measure.pi fun _ : Fin n => ν with hP
  have hn0 : n ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hcard : (Fintype.card (Fin n) : ℝ) = n := by simp
  have hcoord : ∀ i : Fin n, MemLp (fun x : Fin n → ℝ => x i) 2 P := fun i =>
    h2.comp_measurePreserving (measurePreserving_eval (fun _ => ν) i)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsum : MemLp (fun x : Fin n → ℝ => ∑ i, x i) 2 P :=
    memLp_finsetSum (f := fun i (x : Fin n → ℝ) => x i) Finset.univ fun i _ => hcoord i
  have hmean : MemLp (fun x : Fin n → ℝ => sampleMean x) 2 P := by
    have h := hsum.const_mul ((Fintype.card (Fin n) : ℝ)⁻¹)
    convert h using 2 with x
    rw [sampleMean_eq_sum_div, div_eq_inv_mul]
  have hRm : AEStronglyMeasurable (fun x : Fin n → ℝ =>
      (∑ i, (x i - sampleMean x) ^ 3) / sxy x x * (sampleMean x - m)) P := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [sxy, sampleMean_eq_sum_div]
    fun_prop
  have hB : Integrable (fun x : Fin n → ℝ =>
      ∑ i, (x i - sampleMean x) ^ 2 + n * (sampleMean x - m) ^ 2) P :=
    (integrable_finsetSum _ fun i _ => ((hcoord i).sub hmean).integrable_sq).add
      ((hmean.sub (memLp_const m)).integrable_sq.const_mul _)
  have hR : Integrable (fun x : Fin n → ℝ =>
      (∑ i, (x i - sampleMean x) ^ 3) / sxy x x * (sampleMean x - m)) P :=
    hB.mono' hRm (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact abs_correction_le m x)
  refine ⟨hR, ?_⟩
  -- the fitted estimate almost everywhere
  have hae : (fun x => adjusted (fun x : Fin n → ℝ => sampleMean (g ∘ x)) sampleMean m
      (olsSlope x (g ∘ x)) x) =ᵐ[P] fun x =>
      c₀ + c₁ * m + c₂ * sampleMean (fun i => x i ^ 2) -
        2 * c₂ * (sampleMean x * (sampleMean x - m)) -
        c₂ * ((∑ i, (x i - sampleMean x) ^ 3) / sxy x x * (sampleMean x - m)) := by
    filter_upwards [ae_ne_pi (ν := ν) hn] with x hx
    refine fitted_quadratic_eq hn0 c₀ c₁ c₂ m g hg x fun hS => hx ?_
    rw [sub_eq_zero.1 (sub_sampleMean_eq_zero_of_sxy_self_eq_zero hS _),
      sub_eq_zero.1 (sub_sampleMean_eq_zero_of_sxy_self_eq_zero hS _)]
  have hsq : Integrable (fun x : Fin n → ℝ => sampleMean fun i => x i ^ 2) P := by
    simp only [sampleMean_eq_sum_div]
    exact (integrable_finsetSum _ fun i _ => (hcoord i).integrable_sq).div_const _
  have hxm : Integrable (fun x : Fin n → ℝ => sampleMean x * (sampleMean x - m)) P :=
    hmean.integrable_mul (hmean.sub (memLp_const m))
  -- the three expectations
  have hci : ∀ (f : ℝ → ℝ), AEStronglyMeasurable f ν → ∀ i : Fin n,
      ∫ x, f (x i) ∂P = ∫ y, f y ∂ν := fun f hf i => integral_comp_eval hf
  have hE1 : ∫ x, sampleMean x ∂P = m := by
    simp only [sampleMean_eq_sum_div]
    exact integral_sample_mean (fun i => (hcoord i).integrable one_le_two)
      fun i => (hci (fun y => y) aestronglyMeasurable_id i).trans hm
  have hE2 : ∫ x, (sampleMean fun i => x i ^ 2) ∂P = ∫ y, y ^ 2 ∂ν := by
    simp only [sampleMean_eq_sum_div]
    exact integral_sample_mean (fun i => (hcoord i).integrable_sq)
      fun i => hci (fun y => y ^ 2) (by fun_prop) i
  have hvar : Var[fun x : Fin n → ℝ => sampleMean x; P] = Var[id; ν] / n := by
    simp only [sampleMean_eq_sum_div]
    rw [variance_sample_mean (fun i => hcoord i)
      (iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id), hcard]
    intro i
    rw [← variance_id_map (measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ => ν) i).map_eq]
  have hE3 : ∫ x, sampleMean x * (sampleMean x - m) ∂P = Var[id; ν] / n := by
    have e : (fun x : Fin n → ℝ => sampleMean x * (sampleMean x - m)) =
        fun x => (sampleMean x - m) ^ 2 + m * (sampleMean x - m) := by
      funext x
      ring
    have hA : Integrable (fun x : Fin n → ℝ => (sampleMean x - m) ^ 2) P :=
      (hmean.sub (memLp_const m)).integrable_sq
    have hB : Integrable (fun x : Fin n → ℝ => m * (sampleMean x - m)) P :=
      ((hmean.integrable one_le_two).sub (integrable_const m)).const_mul m
    have hC : Integrable (fun x : Fin n → ℝ => sampleMean x) P := hmean.integrable one_le_two
    rw [e, integral_add hA hB, integral_const_mul, integral_sub hC (integrable_const m), hE1,
      ← hvar, variance_eq_integral hC.aemeasurable, hE1]
    simp
  have hg_int : ∫ y, g y ∂ν = c₀ + c₁ * m + c₂ * ∫ y, y ^ 2 ∂ν := by
    have i1 : Integrable (fun y : ℝ => c₁ * y) ν := (h2.integrable one_le_two).const_mul c₁
    have i2 : Integrable (fun y : ℝ => c₀ + c₁ * y) ν := (integrable_const c₀).add i1
    have i3 : Integrable (fun y : ℝ => c₂ * y ^ 2) ν := h2.integrable_sq.const_mul c₂
    simp only [hg]
    rw [integral_add i2 i3, integral_add (integrable_const c₀) i1, integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      show (∫ y, y ∂ν) = m from hm]
  have jA : Integrable (fun x : Fin n → ℝ =>
      c₀ + c₁ * m + c₂ * sampleMean fun i => x i ^ 2) P :=
    (integrable_const _).add (hsq.const_mul c₂)
  have jB : Integrable (fun x : Fin n → ℝ => 2 * c₂ * (sampleMean x * (sampleMean x - m))) P :=
    hxm.const_mul _
  have jAB : Integrable (fun x : Fin n → ℝ => (c₀ + c₁ * m + c₂ * sampleMean fun i => x i ^ 2) -
      2 * c₂ * (sampleMean x * (sampleMean x - m))) P := jA.sub jB
  have jC : Integrable (fun x : Fin n → ℝ =>
      c₂ * ((∑ i, (x i - sampleMean x) ^ 3) / sxy x x * (sampleMean x - m))) P := hR.const_mul c₂
  have jD : Integrable (fun x : Fin n → ℝ => c₂ * sampleMean fun i => x i ^ 2) P :=
    hsq.const_mul c₂
  rw [integral_congr_ae hae, integral_sub jAB jC, integral_sub jA jB,
    integral_add (integrable_const _) jD, integral_const, integral_const_mul, integral_const_mul,
    integral_const_mul, hE2, hE3, hg_int]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

/-- **For $n \ge 2$ independent Gaussian draws of mean $\mu$ and variance $v > 0$, and
$g(y) = c_0 + c_1 y + c_2 y^2$, the control-variate estimate with the least-squares coefficient
fitted on the same draws has mean $E g(X) - 2 c_2 v / n$.** Let $X_1, \dots, X_n$, with $n \ge 2$,
be independent draws from the Gaussian law of mean $\mu$ and variance $v > 0$, let
$g(y) = c_0 + c_1 y + c_2 y^2$, let $\bar X$ and $\bar Y$ be the means of the $X_i$ and of the
$g(X_i)$, $\hat b$ the least-squares slope of the $g(X_i)$ on the $X_i$, and
$\hat\theta = \bar Y - \hat b(\bar X - \mu)$. Then $E\hat\theta = E g(X) - 2 c_2 v / n$.

Source: in substance, that a coefficient fitted on the same runs makes the estimate biased, by a
term of order $1/n$, is in S. S. Lavenberg and P. D. Welch, *A perspective on the use of control
variables to increase the efficiency of Monte Carlo simulations*, Management Science 27 (1981); in
substance, the leading term of order $1/n$ of the bias of the regression estimator of a mean is in
W. G. Cochran, *Sampling Techniques*, 3rd ed., Wiley (1977). Derived here: this exact value, with
its proof. -/
theorem integral_fitted_gaussian {m : ℝ} {v : NNReal} (hv : v ≠ 0) (hn : 2 ≤ n)
    (c₀ c₁ c₂ : ℝ) (g : ℝ → ℝ) (hg : ∀ y, g y = c₀ + c₁ * y + c₂ * y ^ 2) :
    ∫ x, adjusted (fun x : Fin n → ℝ => sampleMean (g ∘ x)) sampleMean m (olsSlope x (g ∘ x)) x
        ∂(Measure.pi fun _ => gaussianReal m v) =
      ∫ y, g y ∂(gaussianReal m v) - 2 * c₂ * v / n := by
  have := nullSingletonClass_gaussianReal (μ := m) hv
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨-, h⟩ := integral_fitted_quadratic (ν := gaussianReal m v)
    (memLp_id_gaussianReal' 2 (by simp)) integral_id_gaussianReal hn c₀ c₁ c₂ g hg
  rw [h, variance_id_gaussianReal]
  set P := Measure.pi fun _ : Fin n => gaussianReal m v with hP
  set H : (Fin n → ℝ) → ℝ := fun r => (∑ i, r i ^ 3) / ∑ i, r i * r i with hH
  have hHm : Measurable H := by
    simp only [hH]
    fun_prop
  have hcardn : (Fintype.card (Fin n) : ℝ) = n := by simp
  have hind := (indepFun_sampleMean_residual (n := n) m v).comp
    (measurable_id.sub_const m) hHm
  have hR : (fun x : Fin n → ℝ =>
      (∑ i, (x i - sampleMean x) ^ 3) / sxy x x * (sampleMean x - m)) =
      ((fun y => y - m) ∘ fun x : Fin n → ℝ => (∑ i, x i) / n) *
        (H ∘ fun x : Fin n → ℝ => fun i => x i - (∑ j, x j) / n) := by
    funext x
    simp only [Pi.mul_apply, Function.comp_apply, hH, sxy, sampleMean_eq_sum_div, hcardn]
    ring
  have hE : ∫ x, (∑ i, x i) / n - m ∂P = 0 := by
    have hint : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => x i) P := fun i =>
      ((memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
        (measurePreserving_eval (fun _ => gaussianReal m v) i)).integrable one_le_two
    have hS : Integrable (fun x : Fin n → ℝ => (∑ i, x i) / n) P :=
      (integrable_finsetSum _ fun i _ => hint i).div_const _
    rw [integral_sub hS (integrable_const m), integral_const, probReal_univ, one_smul]
    have := integral_sample_mean (μ := P) (fun i => hint i) fun i =>
      (integral_comp_eval (μ := fun _ : Fin n => gaussianReal m v) (i := i) (f := fun y : ℝ => y)
        aestronglyMeasurable_id).trans integral_id_gaussianReal
    rw [hcardn] at this
    rw [this, sub_self]
  have key := IndepFun.integral_mul_eq_mul_integral hind
    (Measurable.aestronglyMeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (hHm.comp (by fun_prop)))
  have hzero : ∫ x, (∑ i, (x i - sampleMean x) ^ 3) / sxy x x * (sampleMean x - m) ∂P = 0 := by
    rw [hR]
    change ∫ x, (((fun y : ℝ => id y - m) ∘ fun x : Fin n → ℝ => (∑ i, x i) / (n : ℝ)) *
      H ∘ fun (x : Fin n → ℝ) (i : Fin n) => x i - (∑ j, x j) / (n : ℝ)) x
        ∂(Measure.pi fun _ => gaussianReal m v) = 0
    rw [key]
    convert zero_mul _
    simpa [Function.comp_def] using hE
  rw [hzero]
  ring

end MathlibExt.Probability.ControlVariate
