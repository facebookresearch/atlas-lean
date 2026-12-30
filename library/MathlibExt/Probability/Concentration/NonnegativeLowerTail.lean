/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Lower tail of a sum of nonnegative independent variables

Let $X_1, \dots, X_n$ be independent random variables that are nonnegative and have finite
second moments, let $S = X_1 + \dots + X_n$ and $V = \sum_i \mathbb E[X_i^2]$. For $t \ge 0$,
$S$ falls below its mean by $t$ or more with probability at most $\exp(-t^2 / (2V))$. No upper
bound on the variables is needed, unlike for the inequalities of Hoeffding and Bernstein.

## Main statements

* `ProbabilityTheory.measureReal_sum_le_sub_le_of_nonneg`: the bound for $V > 0$, and
  probability $0$ for $V = 0$ and $t > 0$.

## Implementation notes

For $y \ge 0$, $e^{-y} \le 1 - y + y^2 / 2$, which follows from $e^y \ge 1 + y + y^2 / 2$. So for
$\lambda \ge 0$ each factor of the moment-generating function of $-S$ satisfies
$\mathbb E[e^{-\lambda X_i}] \le \exp(-\lambda \mathbb E[X_i] + \lambda^2 \mathbb E[X_i^2] / 2)$.
Independence multiplies the factors, the Chernoff bound gives
$\exp(-\lambda t + \lambda^2 V / 2)$ for every $\lambda \ge 0$, and $\lambda = t / V$ gives the
claim. When $V = 0$ the bound $e^{-\lambda t}$ holds for every $\lambda \ge 0$, so the probability
is $0$ when $t > 0$.
-/

public section

open MeasureTheory Real Filter

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

-- For `y ≥ 0`, `exp (-y) ≤ 1 - y + y ^ 2 / 2`.
private theorem exp_neg_le_one_sub_add_sq_half {y : ℝ} (hy : 0 ≤ y) :
    exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have hpos : 0 < 1 + y + y ^ 2 / 2 := by positivity
  have hprod : (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2) = 1 + y ^ 4 / 4 := by ring
  calc exp (-y) = (exp y)⁻¹ := exp_neg y
    _ ≤ (1 + y + y ^ 2 / 2)⁻¹ := inv_anti₀ hpos (quadratic_le_exp_of_nonneg hy)
    _ ≤ 1 - y + y ^ 2 / 2 := by
        rw [inv_eq_one_div, div_le_iff₀ hpos, hprod]
        have := pow_nonneg hy 4
        linarith

/-- **For a random variable $X \ge 0$ almost surely with a finite second moment under a probability
measure, and $l \ge 0$,
$\mathbb E[e^{-l X}] \le \exp\bigl(-l\, \mathbb E[X] + l^2\, \mathbb E[X^2] / 2\bigr)$.**

Source: derived here. -/
theorem mgf_neg_le_of_nonneg [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX0 : 0 ≤ᵐ[μ] X)
    (hX2 : MemLp X 2 μ) {l : ℝ} (hl : 0 ≤ l) :
    mgf X μ (-l) ≤ exp (-l * μ[X] + l ^ 2 * μ[fun ω ↦ X ω ^ 2] / 2) := by
  have hX1 : Integrable X μ := hX2.integrable one_le_two
  have hXsq : Integrable (fun ω ↦ X ω ^ 2) μ := hX2.integrable_sq
  have hexp : Integrable (fun ω ↦ exp (-l * X ω)) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (measurable_exp.comp_aemeasurable
        (hX2.aestronglyMeasurable.aemeasurable.const_mul (-l))).aestronglyMeasurable
    · filter_upwards [hX0] with ω hω
      have h0 : (0 : ℝ) ≤ X ω := hω
      rw [norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.2 (by nlinarith [mul_nonneg hl h0])
  have h1 : Integrable (fun ω ↦ 1 - l * X ω) μ := (integrable_const 1).sub (hX1.const_mul l)
  have h2 : Integrable (fun ω ↦ l ^ 2 * X ω ^ 2 / 2) μ := (hXsq.const_mul (l ^ 2)).div_const 2
  have hpoly : Integrable (fun ω ↦ 1 - l * X ω + l ^ 2 * X ω ^ 2 / 2) μ := h1.add h2
  have hint : (∫ ω, (1 - l * X ω + l ^ 2 * X ω ^ 2 / 2) ∂μ) =
      1 - l * μ[X] + l ^ 2 * μ[fun ω ↦ X ω ^ 2] / 2 := by
    rw [integral_add h1 h2, integral_sub (integrable_const 1) (hX1.const_mul l), integral_const,
      integral_const_mul, integral_div, integral_const_mul]
    simp
  calc mgf X μ (-l) = ∫ ω, exp (-l * X ω) ∂μ := rfl
    _ ≤ ∫ ω, (1 - l * X ω + l ^ 2 * X ω ^ 2 / 2) ∂μ := by
        refine integral_mono_ae hexp hpoly ?_
        filter_upwards [hX0] with ω hω
        have h := exp_neg_le_one_sub_add_sq_half (mul_nonneg hl (hω : (0 : ℝ) ≤ X ω))
        rw [neg_mul]
        calc exp (-(l * X ω)) ≤ 1 - l * X ω + (l * X ω) ^ 2 / 2 := h
          _ = 1 - l * X ω + l ^ 2 * X ω ^ 2 / 2 := by ring
    _ = 1 - l * μ[X] + l ^ 2 * μ[fun ω ↦ X ω ^ 2] / 2 := hint
    _ ≤ exp (-l * μ[X] + l ^ 2 * μ[fun ω ↦ X ω ^ 2] / 2) := by
        have := add_one_le_exp (-l * μ[X] + l ^ 2 * μ[fun ω ↦ X ω ^ 2] / 2)
        linarith

-- The Chernoff bound at every `l ≥ 0`.
private theorem measureReal_sum_le_sub_le_exp [Fintype ι] {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_nonneg : ∀ i, 0 ≤ᵐ[μ] X i) (h_sq : ∀ i, MemLp (X i) 2 μ)
    (t : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    μ.real {ω | ∑ i, X i ω ≤ ∑ i, μ[X i] - t} ≤
      exp (-l * t + l ^ 2 * (∑ i, μ[fun ω ↦ X i ω ^ 2]) / 2) := by
  have := h_indep.isProbabilityMeasure
  set S : Ω → ℝ := ∑ i, X i with hS
  have hSapply (ω : Ω) : S ω = ∑ i, X i ω := by simp [hS]
  have hS0 : 0 ≤ᵐ[μ] S := by
    filter_upwards [ae_all_iff.2 h_nonneg] with ω hω
    rw [hSapply]
    exact Finset.sum_nonneg fun i _ ↦ hω i
  have hmeasS : AEMeasurable S μ := by
    rw [hS]
    exact Finset.aemeasurable_sum _ fun i _ ↦ (h_sq i).aestronglyMeasurable.aemeasurable
  have hint : Integrable (fun ω ↦ exp (-l * S ω)) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (measurable_exp.comp_aemeasurable (hmeasS.const_mul (-l))).aestronglyMeasurable
    · filter_upwards [hS0] with ω hω
      have h0 : (0 : ℝ) ≤ S ω := hω
      rw [norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.2 (by nlinarith [mul_nonneg hl h0])
  have hch := measure_le_le_exp_mul_mgf (X := S) (μ := μ) (∑ i, μ[X i] - t) (neg_nonpos.2 hl) hint
  have hprod : mgf S μ (-l) = ∏ i, mgf (X i) μ (-l) := by
    rw [hS]
    exact h_indep.mgf_sum₀ (fun i ↦ (h_sq i).aestronglyMeasurable.aemeasurable) Finset.univ
  have hle : ∏ i, mgf (X i) μ (-l) ≤
      exp (∑ i, (-l * μ[X i] + l ^ 2 * μ[fun ω ↦ X i ω ^ 2] / 2)) := by
    rw [exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ ↦ mgf_nonneg)
      fun i _ ↦ mgf_neg_le_of_nonneg (h_nonneg i) (h_sq i) hl
  have hset : {ω | ∑ i, X i ω ≤ ∑ i, μ[X i] - t} = {ω | S ω ≤ ∑ i, μ[X i] - t} := by
    ext ω
    simp [hSapply]
  calc μ.real {ω | ∑ i, X i ω ≤ ∑ i, μ[X i] - t}
      = μ.real {ω | S ω ≤ ∑ i, μ[X i] - t} := by rw [hset]
    _ ≤ exp (-(-l) * (∑ i, μ[X i] - t)) * mgf S μ (-l) := hch
    _ ≤ exp (-(-l) * (∑ i, μ[X i] - t)) *
        exp (∑ i, (-l * μ[X i] + l ^ 2 * μ[fun ω ↦ X i ω ^ 2] / 2)) := by
        rw [hprod]
        exact mul_le_mul_of_nonneg_left hle (exp_pos _).le
    _ = exp (-l * t + l ^ 2 * (∑ i, μ[fun ω ↦ X i ω ^ 2]) / 2) := by
        rw [← exp_add]
        congr 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
        ring

/-- **Lower tail of a sum of nonnegative independent variables.** Let $(X_i)_{i \in I}$ be a
family of real random variables indexed by a finite set $I$, mutually independent under a
probability measure, each nonnegative almost surely and with a finite second moment
$\mathbb E[X_i^2]$. Let $S = \sum_{i \in I} X_i$, $m = \sum_{i \in I} \mathbb E[X_i]$ and
$V = \sum_{i \in I} \mathbb E[X_i^2]$, and let $t \ge 0$. Then:

1. if $V > 0$, then $\Pr(S \le m - t) \le \exp\bigl(-t^2 / (2V)\bigr)$;
2. if $V = 0$ and $t > 0$, then $\Pr(S \le m - t) = 0$.

No upper bound on the variables is assumed.

Source: derived here. Background: A. Maurer, *A bound on the deviation probability for sums of
non-negative random variables*, Journal of Inequalities in Pure and Applied Mathematics 4(1), 2003
(not read; unverified). -/
theorem measureReal_sum_le_sub_le_of_nonneg [Fintype ι] {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_nonneg : ∀ i, 0 ≤ᵐ[μ] X i) (h_sq : ∀ i, MemLp (X i) 2 μ)
    {t : ℝ} (ht : 0 ≤ t) :
    (0 < ∑ i, μ[fun ω ↦ X i ω ^ 2] →
      μ.real {ω | ∑ i, X i ω ≤ ∑ i, μ[X i] - t} ≤
        exp (-t ^ 2 / (2 * ∑ i, μ[fun ω ↦ X i ω ^ 2]))) ∧
    (∑ i, μ[fun ω ↦ X i ω ^ 2] = 0 → 0 < t →
      μ.real {ω | ∑ i, X i ω ≤ ∑ i, μ[X i] - t} = 0) := by
  set V := ∑ i, μ[fun ω ↦ X i ω ^ 2] with hV
  refine ⟨fun hVpos ↦ ?_, fun hV0 htpos ↦ ?_⟩
  · have h := measureReal_sum_le_sub_le_exp h_indep h_nonneg h_sq t (div_nonneg ht hVpos.le)
    calc μ.real {ω | ∑ i, X i ω ≤ ∑ i, μ[X i] - t}
        ≤ exp (-(t / V) * t + (t / V) ^ 2 * V / 2) := h
      _ = exp (-t ^ 2 / (2 * V)) := by
          congr 1
          field_simp
          ring
  · -- The bound `exp (-l t)` holds for every `l ≥ 0`, and it tends to `0`.
    have hbound : ∀ᶠ l in atTop, μ.real {ω | ∑ i, X i ω ≤ ∑ i, μ[X i] - t} ≤ exp (-(l * t)) := by
      filter_upwards [eventually_ge_atTop 0] with l hl
      have h := measureReal_sum_le_sub_le_exp h_indep h_nonneg h_sq t hl
      rw [← hV, hV0] at h
      simpa using h
    have hlim : Tendsto (fun l : ℝ ↦ exp (-(l * t))) atTop (nhds 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const htpos)
    exact le_antisymm (ge_of_tendsto hlim hbound) measureReal_nonneg

end ProbabilityTheory
