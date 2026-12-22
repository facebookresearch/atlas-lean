/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Probability.ContinuousDistributions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators

namespace InformationTheory

private abbrev stdNoise := gaussianReal 0 1

private def thresholdLoss (t b x : ℝ) : ℝ :=
  ((if t ≤ |b + x| then b + x else 0) - b) ^ 2

private lemma thresholdLoss_measurable (t b : ℝ) : Measurable (thresholdLoss t b) := by
  unfold thresholdLoss
  apply Measurable.pow_const
  apply Measurable.sub _ measurable_const
  exact Measurable.ite
    (measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_const.add measurable_id)))
    (measurable_const.add measurable_id) measurable_const

-- A retained signal incurs noise squared. A discarded signal has magnitude
-- at most t + |x|, without any bound on the original signal size.
private lemma active_risk (t b : ℝ) (ht : 0 ≤ t) :
    Integrable (thresholdLoss t b) stdNoise ∧
      (∫ x, thresholdLoss t b x ∂stdNoise) ≤ (t + 1) ^ 2 := by
  have pt (x : ℝ) : thresholdLoss t b x ≤ (1 + t) * x ^ 2 + (t ^ 2 + t) := by
    by_cases h : t ≤ |b + x|
    · simp only [thresholdLoss, ite_eq_left h, add_sub_cancel_left]
      nlinarith only [mul_nonneg ht (sq_nonneg x), sq_nonneg t, ht]
    · have hab : |b| ≤ |b + x| + |x| := by
        simpa only [add_sub_cancel_right] using abs_sub (b + x) x
      have hmag : |b| ≤ t + |x| := by linarith [lt_of_not_ge h]
      have hsq := pow_le_pow_left₀ (abs_nonneg b) hmag 2
      have hab2 : 2 * |x| ≤ 1 + x ^ 2 := by
        nlinarith only [sq_nonneg (|x| - 1), sq_abs x]
      simp only [thresholdLoss, ite_eq_right h, zero_sub, even_two.neg_pow]
      calc
        b ^ 2 ≤ (t + |x|) ^ 2 := by simpa only [sq_abs] using hsq
        _ = t ^ 2 + 2 * t * |x| + x ^ 2 := by
          rw [← sq_abs x]
          ring
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hab2 ht]
  have h2 : Integrable (fun x : ℝ => x ^ 2) stdNoise :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hx2 : (∫ x : ℝ, x ^ 2 ∂stdNoise) = 1 := by
    simpa using
      MathlibExt.Probability.ContinuousDistributions.integral_sub_sq_gaussianReal 0 1
  have hi : Integrable (fun x : ℝ => (1 + t) * x ^ 2 + (t ^ 2 + t)) stdNoise :=
    (h2.const_mul _).add (integrable_const _)
  have hL : Integrable (thresholdLoss t b) stdNoise :=
    hi.mono_nonneg (thresholdLoss_measurable t b).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ pt)
  refine ⟨hL, ?_⟩
  calc
    _ ≤ ∫ x : ℝ, (1 + t) * x ^ 2 + (t ^ 2 + t) ∂stdNoise := integral_mono hL hi pt
    _ = _ := by
      rw [integral_add (h2.const_mul _) (integrable_const _), integral_const_mul, hx2]
      simp only [integral_const, probReal_univ, one_smul, mul_one]
      ring

-- No Mills ratio or asymptotic estimate is used here.
private lemma null_risk (s : ℝ) (hs : 0 ≤ s) :
    (∫ x, thresholdLoss (s + 1) 0 x ∂stdNoise) ≤ 8 * exp (-(s ^ 2) / 2) := by
  let t := s + 1
  let c := 4 * exp (-s * t - 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hi (u : ℝ) : Integrable (fun x : ℝ => exp (u * x)) stdNoise :=
    integrable_exp_mul_gaussianReal (μ := 0) (v := 1) u
  have mg (u : ℝ) : (∫ x : ℝ, exp (u * x) ∂stdNoise) = exp (u ^ 2 / 2) := by
    change mgf id (gaussianReal 0 1) u = _
    rw [mgf_id_gaussianReal]
    simp
  have pt (x : ℝ) :
      thresholdLoss t 0 x ≤ c * (exp (t * x) + exp ((-t) * x)) := by
    by_cases hx : t ≤ |x|
    · have hhalf : |x| / 2 ≤ exp (|x| / 2 - 1) := by
        linarith only [Real.add_one_le_exp (|x| / 2 - 1)]
      have hpow := pow_le_pow_left₀ (div_nonneg (abs_nonneg x) (by norm_num)) hhalf 2
      have heq : exp (|x| / 2 - 1) ^ 2 = exp (|x| - 2) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      rw [heq, div_pow, sq_abs] at hpow
      have hstep : |x| - 2 ≤ t * |x| - s * t - 2 := by
        dsimp only [t] at hx ⊢
        nlinarith only [mul_nonneg hs (sub_nonneg.mpr hx)]
      have hsign : exp (t * |x|) ≤ exp (t * x) + exp ((-t) * x) := by
        by_cases h0 : 0 ≤ x
        · rw [abs_of_nonneg h0]
          linarith only [Real.exp_pos ((-t) * x)]
        · rw [abs_of_neg (lt_of_not_ge h0), mul_neg, neg_mul]
          linarith only [Real.exp_pos (t * x)]
      simp only [thresholdLoss, zero_add, ite_eq_left hx, sub_zero]
      calc
        x ^ 2 ≤ 4 * exp (|x| - 2) := by linarith only [hpow]
        _ ≤ 4 * exp (t * |x| - s * t - 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hstep) (by norm_num)
        _ = c * exp (t * |x|) := by
          dsimp only [c]
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsign hc
    · simp only [thresholdLoss, zero_add, ite_eq_right hx, sub_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg hc (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hL := (active_risk t 0 (by dsimp [t]; linarith)).1
  calc
    _ ≤ ∫ x : ℝ, c * (exp (t * x) + exp ((-t) * x)) ∂stdNoise :=
      integral_mono hL (((hi t).add (hi (-t))).const_mul c) pt
    _ = c * (exp (t ^ 2 / 2) + exp (t ^ 2 / 2)) := by
      rw [integral_const_mul, integral_add (hi t) (hi (-t)), mg, mg]
      simp
    _ = 8 * exp (-s * t - 2 + t ^ 2 / 2) := by
      dsimp only [c]
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      dsimp only [t]
      nlinarith

/-- **Hard thresholding controls total mean square error for a sparse Gaussian signal.**

Let $1\le k\le d$ and suppose $\theta$ vanishes outside a set of at most $k$
coordinates. Observe $X_i=\theta_i+Z_i$, where each $Z_i$ is standard normal.
Put $s=\sqrt{2\log(d/k)}$. Keep $X_i$ if $|X_i|\ge s+1$ and return zero
otherwise. The squared Euclidean loss is integrable and its expectation is at
most $k((s+2)^2+8)$. No coordinate-independence hypothesis is needed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
Remark 30.3, (30.12), p. 589, and Exercise VI.13(b,d), (VI.18)–(VI.19),
p. 666. The exercise asks for an estimator attaining the sharp asymptotic upper
rate in the independent Gaussian model. The cutoff and finite remainder here
are derived; no minimax lower bound is asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem sparse_hard_threshold_risk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d k : ℕ}
    (hk : 0 < k) (hkd : k ≤ d) (θ : Fin d → ℝ) (S : Finset (Fin d))
    (hS : S.card ≤ k) (hout : ∀ i, i ∉ S → θ i = 0)
    (Z : Fin d → Ω → ℝ) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) :
    let s := Real.sqrt (2 * Real.log ((d : ℝ) / k))
    let est := fun i ω => if s + 1 ≤ |θ i + Z i ω| then θ i + Z i ω else 0
    Integrable (fun ω => ∑ i, (est i ω - θ i) ^ 2) P ∧
      (∫ ω, ∑ i, (est i ω - θ i) ^ 2 ∂P) ≤ (k : ℝ) * ((s + 2) ^ 2 + 8) := by
  classical
  intro s est
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkd)
  have hratio : 1 ≤ (d : ℝ) / k := (one_le_div hkR).2 (by exact_mod_cast hkd)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * Real.log ((d : ℝ) / k) :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg hratio))
  have ex : exp (-(s ^ 2) / 2) = (k : ℝ) / d := by
    rw [show -(s ^ 2) / 2 = -Real.log ((d : ℝ) / k) by rw [hs2]; ring,
      Real.exp_neg, Real.exp_log (div_pos hdR hkR)]
    simp
  let e := fun i ω => thresholdLoss (s + 1) (θ i) (Z i ω)
  have ht : 0 ≤ s + 1 := by linarith
  have hi (i) : Integrable (e i) P :=
    (hZ i).integrable_comp (f := thresholdLoss (s + 1) (θ i))
      (active_risk _ _ ht).1
  have law (i) : (∫ ω, e i ω ∂P) =
      ∫ x, thresholdLoss (s + 1) (θ i) x ∂stdNoise :=
    (hZ i).integral_comp (f := thresholdLoss (s + 1) (θ i))
      (thresholdLoss_measurable _ _).aestronglyMeasurable
  have ha (i) : (∫ ω, e i ω ∂P) ≤ (s + 2) ^ 2 := by
    rw [law]
    simpa only [show s + 1 + 1 = s + 2 by ring] using (active_risk _ (θ i) ht).2
  have hz (i) (h : i ∉ S) : (∫ ω, e i ω ∂P) ≤ 8 * ((k : ℝ) / d) := by
    rw [law, hout i h, ← ex]
    exact null_risk s hs
  change Integrable (fun ω => ∑ i, e i ω) P ∧ _
  refine ⟨integrable_finsetSum univ (fun i _ => hi i), ?_⟩
  change (∫ ω, ∑ i, e i ω ∂P) ≤ _
  rw [integral_finsetSum univ fun i _ => hi i]
  calc
    _ = (∑ i ∈ S, ∫ ω, e i ω ∂P) + ∑ i ∈ Sᶜ, ∫ ω, e i ω ∂P :=
      (sum_add_sum_compl S _).symm
    _ ≤ (∑ _i ∈ S, (s + 2) ^ 2) + ∑ _i ∈ Sᶜ, 8 * ((k : ℝ) / d) :=
      add_le_add (sum_le_sum fun i _ => ha i)
        (sum_le_sum fun i h => hz i (mem_compl.mp h))
    _ ≤ (k : ℝ) * (s + 2) ^ 2 + (d : ℝ) * (8 * ((k : ℝ) / d)) := by
      simp only [sum_const, nsmul_eq_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (sq_nonneg _)
      · have hcard : Sᶜ.card ≤ d := by simpa using card_le_univ Sᶜ
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by field_simp [hdR.ne']

end InformationTheory
