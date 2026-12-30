/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialTrials
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# How often should a long answer be checked?

An answer needs $H$ correct steps in a row, and each step is right with probability $p$. After every
block of $m$ steps a verifier checks the block, at a cost of $c$ steps, and a wrong block is written
again from its beginning. How long should the blocks be?

Let $H = mN$, $m \ge 1$ and $0 < p \le 1$. A try of a block costs $m + c$. Assume that the number of
tries of each block is geometric with parameter $p^m$. Its mean is $p^{-m}$, and the mean total cost
is $H \varphi(m)$ with $\varphi(m) = (1 + c/m) p^{-m}$, by linearity of the mean. With a single
block ($m = H$) the mean cost is $(H + c) p^{-H}$; with blocks of a fixed length $m$ it is $H$ times
the constant $\varphi(m)$. For $0 < p < 1$ and $c > 0$, with $\lambda = \log(1/p)$, the function
$\varphi$ decreases up to the positive root $m^*$ of $m^2 + cm = c/\lambda$ and increases after it,
so the integer length with the least cost per step $\varphi$ is one of the integers around $m^*$, or
$1$; and $\sqrt{c/\lambda} - c/2 \le m^* \le \sqrt{c/\lambda}$. These lengths need not divide $H$,
and only the divisors of $H$ are block lengths of an answer of $H$ steps. For $p = 9/10$ and $c =
1$, $2 < m^* < 3$ and the cost per step is least at $3$ among the integer lengths, with $\varphi(3)
< \varphi(2) < \varphi(4)$.

## Main results

* `mean_block_verification_cost`: the mean number of tries of a block and the mean total cost.
* `best_block_length`: the best length, the monotonicity of the cost per step around it, the bounds
  on it and the cost there.

## Implementation notes

The cost per step is `stepCost`, with the real power, and the best length is `bestLength`. The
number of tries of a block has the law `geometricTrialsPMF (p ^ m)`.

* The mean of a number of tries is computed on the law, a measure on the natural numbers, from the
  mean of the geometric law (`hasSum_mul_geometricTrialsPMF`); the mean total cost follows by
  linearity, with no independence between the blocks.
* With $\varphi(x) = (1 + c/x) e^{\lambda x}$, the derivative is
  $e^{\lambda x} (\lambda x^2 + \lambda c x - c) / x^2$, which is
  $e^{\lambda x} \lambda (x - m^*)(x + m^* + c) / x^2$,
  negative before $m^*$ and positive after it.
* The bounds come from $m^{*2} + c m^* = c/\lambda$: $m^{*2} \le c/\lambda \le (m^* + c/2)^2$, and
  $\lambda m^* (m^* + c) = c$.

## References

* J. W. Young, *A First Order Approximation to the Optimum Checkpoint Interval*, Communications of
  the ACM 17 (1974) (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.BlockVerification

open Finset MeasureTheory ProbabilityTheory Set

/-! ### Definitions -/

/-- **Mean cost per step with blocks of a given length.** For reals $p$, $c$ and $x$, $\varphi(x) =
(1 + c/x)/p^x$, with every quotient by $0$ read as $0$ and the real power $p^x$, which is $e^{x \log
p}$ for $p > 0$. For $0 < p \le 1$ and integer $x \ge 1$, it is the mean cost per step of a block
when each try costs $x + c$ and the number of tries is geometric with parameter $p^x$.

Source: introduced here. -/
noncomputable def stepCost (p c x : ℝ) : ℝ :=
  (1 + c / x) / p ^ x

/-- **Best length of a checked block.** For reals $p$ and $c$, with $\lambda = \log(1/p)$, $m^* =
\bigl(-c + \sqrt{c^2 + 4c/\lambda}\bigr)/2$, where $1/0 = 0$, $x/0 = 0$, $\log 0 = 0$, $\log x =
\log |x|$ for $x < 0$, and $\sqrt t = 0$ for $t < 0$. For $0 < p < 1$ and $c > 0$ it is the positive
root of $x^2 + c x = c/\lambda$.

Source: introduced here. -/
noncomputable def bestLength (p c : ℝ) : ℝ :=
  (-c + √(c ^ 2 + 4 * c / Real.log p⁻¹)) / 2

/-! ### The mean cost -/

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ}

-- A number of tries with the geometric law of parameter `q` is integrable, with mean `1 / q`.
private theorem integrable_and_integral (hX : Measurable X) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hlaw : ∀ d, μ.real (X ⁻¹' {d}) = geometricTrialsPMF q d) :
    Integrable (fun ω => (X ω : ℝ)) μ ∧ ∫ ω, (X ω : ℝ) ∂μ = 1 / q := by
  have hmass : ∀ d, (μ.map X).real {d} = geometricTrialsPMF q d := fun d => by
    rw [map_measureReal_apply hX (measurableSet_singleton d), hlaw]
  have hsum := hasSum_mul_geometricTrialsPMF hq0 hq1
  have hint : Integrable (fun n : ℕ => (n : ℝ)) (μ.map X) := by
    rw [← Measure.sum_smul_dirac (μ.map X), integrable_sum_dirac_iff fun n => measure_ne_top _ _]
    refine hsum.summable.congr fun n => ?_
    rw [← measureReal_def, hmass, Real.norm_natCast, mul_comm]
  have hint' : Integrable (fun ω => (X ω : ℝ)) μ :=
    (integrable_map_measure (by fun_prop) hX.aemeasurable).mp hint
  refine ⟨hint', ?_⟩
  rw [← integral_map hX.aemeasurable (by fun_prop), integral_countable hint]
  refine hsum.tsum_eq ▸ tsum_congr fun n => ?_
  rw [hmass, smul_eq_mul, mul_comm]

end Mean

/-- **The mean cost of an answer of $H = mN$ steps checked in blocks of $m \ge 1$ steps at cost $c$
per check, with a geometric number of tries of parameter $p^m$ per block ($0 < p \le 1$), is $H (1 +
c/m)/p^m$.** An answer of $H = mN$ steps is written in $N$ blocks of $m \ge 1$ steps, and each step
is right with probability $p$, where $0 < p \le 1$. After each block a verifier checks it, at a cost
of $c$ steps, and a wrong block is written again from its beginning. A try of a block of $m$ steps
costs $m + c$. If the tries of a block are independent, each right with probability $p^m$, the
number $T_i$ of tries of the block $i$ has the geometric law $P(T_i = d) = p^m (1 - p^m)^{d - 1}$
for $d \ge 1$; for $p = 1$, a block is right at the first try. Only this law is assumed below. Let
the $T_i$ be random variables for a finite measure, each with this law; the numbers of tries of
different blocks may depend on one another. Then:

1. the mean number of tries of a block is $E[T_i] = 1 / p^m$;
2. the mean total cost is $E\bigl[(m + c) \sum_{i < N} T_i\bigr] = H \varphi(m)$, where
   $\varphi(m) = (1 + c/m) / p^m$ is the mean cost per step.

Source: derived here; item 1 is the mean $1/p^m$ of the geometric law of the number of trials until
the first success. -/
theorem mean_block_verification_cost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {G : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (G i)) {p c : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) {m : ℕ} (hm : 0 < m)
    (hlaw : ∀ i d, μ.real (G i ⁻¹' {d}) = geometricTrialsPMF (p ^ m) d) (N : ℕ) :
    (∀ i, ∫ ω, (G i ω : ℝ) ∂μ = 1 / p ^ m) ∧
    ∫ ω, ((m : ℝ) + c) * ∑ i ∈ range N, (G i ω : ℝ) ∂μ = (m * N : ℕ) * stepCost p c m := by
  have hq0 : 0 < p ^ m := pow_pos hp0 m
  have hq1 : p ^ m ≤ 1 := pow_le_one₀ hp0.le hp1
  have h := fun i => integrable_and_integral (hmeas i) hq0 hq1 (hlaw i)
  refine ⟨fun i => (h i).2, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (h i).1]
  simp_rw [(h _).2]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [sum_const, card_range, nsmul_eq_mul, stepCost, Real.rpow_natCast]
  push_cast
  field_simp

/-! ### The best length -/

section Best

variable {p c : ℝ}

-- The cost per step is `(1 + c / x) e^{λ x}`, with `λ = log (1 / p)`.
private theorem stepCost_eq (hp0 : 0 < p) (x : ℝ) :
    stepCost p c x = (1 + c * x⁻¹) * Real.exp (Real.log p⁻¹ * x) := by
  rw [stepCost, Real.rpow_def_of_pos hp0, div_eq_mul_inv, ← Real.exp_neg, Real.log_inv,
    div_eq_mul_inv]
  ring_nf

-- The derivative of the cost per step.
private theorem hasDerivAt_stepCost (hp0 : 0 < p) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (stepCost p c) (Real.exp (Real.log p⁻¹ * x) / x ^ 2 *
      (Real.log p⁻¹ * x ^ 2 + Real.log p⁻¹ * c * x - c)) x := by
  have h1 : HasDerivAt (fun y => 1 + c * y⁻¹) (c * -(x ^ 2)⁻¹) x :=
    ((hasDerivAt_inv hx).const_mul c).const_add 1
  have h2 : HasDerivAt (fun y => Real.exp (Real.log p⁻¹ * y))
      (Real.exp (Real.log p⁻¹ * x) * Real.log p⁻¹) x :=
    ((hasDerivAt_id x).const_mul (Real.log p⁻¹)).exp.congr_deriv (by simp)
  have h := h1.mul h2
  rw [show stepCost p c = fun y => (1 + c * y⁻¹) * Real.exp (Real.log p⁻¹ * y) from
    funext (stepCost_eq hp0)]
  convert h using 1
  field_simp
  ring

private theorem log_inv_pos (hp0 : 0 < p) (hp1 : p < 1) : 0 < Real.log p⁻¹ :=
  Real.log_pos ((one_lt_inv₀ hp0).mpr hp1)

-- `m*` is the positive root of `x ^ 2 + c x = c / λ`.
private theorem bestLength_sq (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 < c) :
    bestLength p c ^ 2 + c * bestLength p c = c / Real.log p⁻¹ := by
  have hL := log_inv_pos hp0 hp1
  have hD : 0 ≤ c ^ 2 + 4 * c / Real.log p⁻¹ := by positivity
  have hs := Real.sq_sqrt hD
  rw [bestLength]
  set r := √(c ^ 2 + 4 * c / Real.log p⁻¹)
  have h : ((-c + r) / 2) ^ 2 + c * ((-c + r) / 2) = (r ^ 2 - c ^ 2) / 4 := by ring
  rw [h, hs]
  ring

private theorem bestLength_pos (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 < c) : 0 < bestLength p c := by
  have hL := log_inv_pos hp0 hp1
  have h : c < √(c ^ 2 + 4 * c / Real.log p⁻¹) := by
    rw [Real.lt_sqrt hc.le]
    have : 0 < 4 * c / Real.log p⁻¹ := by positivity
    linarith
  rw [bestLength]
  linarith

-- The sign of the derivative: `λ x² + λ c x - c = λ (x - m*) (x + m* + c)`.
private theorem quad_eq (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 < c) (x : ℝ) :
    Real.log p⁻¹ * x ^ 2 + Real.log p⁻¹ * c * x - c =
      Real.log p⁻¹ * (x - bestLength p c) * (x + bestLength p c + c) := by
  have hL := log_inv_pos hp0 hp1
  have h := bestLength_sq hp0 hp1 hc
  have h2 : Real.log p⁻¹ * (bestLength p c ^ 2 + c * bestLength p c) = c := by
    rw [h]
    exact mul_div_cancel₀ c hL.ne'
  nlinarith [h2]

end Best

/-- **For $0 < p < 1$ and $c > 0$, the real extension $(1 + c/x)/p^x$ of the mean cost per step to
$x > 0$ is least at a length $m^*$ between $\sqrt{c/\log(1/p)} - c/2$ and $\sqrt{c/\log(1/p)}$,
which need not divide the number of steps of an answer.** Let $0 < p < 1$, $c > 0$ and $\lambda =
\log(1/p)$. For a real $x > 0$, let $\varphi(x) = (1 + c/x) / p^x$ be the real extension of the mean
cost per step for integer block lengths $m \ge 1$, with cost $m + c$ per try and a geometric number
of tries of parameter $p^m$. Let $m^* = \bigl(-c + \sqrt{c^2 + 4c/\lambda}\bigr)/2$. Then:

1. $m^* > 0$ and $m^{*2} + c m^* = c / \lambda$;
2. $\varphi$ is strictly decreasing on $(0, m^*]$ and strictly increasing on $[m^*, \infty)$;
3. for every integer $m \ge 1$, $\varphi(m)$ is at least the smaller of
   $\varphi(\max(1, \lfloor m^* \rfloor))$ and $\varphi(\lceil m^* \rceil)$: the integer
   length with the least cost per step is one of the integers around $m^*$, or $1$;
4. $\sqrt{c/\lambda} - c/2 \le m^* \le \sqrt{c/\lambda}$;
5. $\lambda m^* = c / (m^* + c) \le 1$, and $\varphi(m^*) \le e \, (1 + c/m^*)$.

The function $\varphi$ does not involve the number $H$ of steps of an answer, but the block lengths
of an answer of $H$ steps are the divisors of $H$, and $m^*$ and the integers around it need not
divide $H$.

Source: derived here. For a checkpoint cost $C$ and a mean time $T_f$ between failures, J. W. Young,
*A First Order Approximation to the Optimum Checkpoint Interval*, Communications of the ACM 17
(1974) gives the first-order optimum interval $\sqrt{2 C T_f}$ between checkpoints, in a model where
a failure is noticed when it happens and the work since the last checkpoint is lost (not read;
unverified); here a block is checked at its end and written again in full when it is wrong, and as
$c\lambda$ tends to zero the best real length is asymptotic to $\sqrt{c/\lambda}$. -/
theorem best_block_length {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 < c) :
    0 < bestLength p c ∧
    bestLength p c ^ 2 + c * bestLength p c = c / Real.log p⁻¹ ∧
    StrictAntiOn (stepCost p c) (Ioc 0 (bestLength p c)) ∧
    StrictMonoOn (stepCost p c) (Ici (bestLength p c)) ∧
    (∀ m : ℕ, 1 ≤ m → min (stepCost p c (max 1 ⌊bestLength p c⌋₊ : ℕ))
        (stepCost p c (⌈bestLength p c⌉₊ : ℕ)) ≤ stepCost p c m) ∧
    bestLength p c ≤ √(c / Real.log p⁻¹) ∧ √(c / Real.log p⁻¹) - c / 2 ≤ bestLength p c ∧
    Real.log p⁻¹ * bestLength p c = c / (bestLength p c + c) ∧
    Real.log p⁻¹ * bestLength p c ≤ 1 ∧
    stepCost p c (bestLength p c) ≤ Real.exp 1 * (1 + c / bestLength p c) := by
  have hL := log_inv_pos hp0 hp1
  have hpos := bestLength_pos hp0 hp1 hc
  have hsq := bestLength_sq hp0 hp1 hc
  set b := bestLength p c with hb
  -- the derivative on `(0, ∞)`
  have hderiv : ∀ x, 0 < x → deriv (stepCost p c) x = Real.exp (Real.log p⁻¹ * x) / x ^ 2 *
      (Real.log p⁻¹ * (x - b) * (x + b + c)) := by
    intro x hx
    rw [(hasDerivAt_stepCost hp0 hx.ne').deriv, quad_eq hp0 hp1 hc]
  have hcont : ContinuousOn (stepCost p c) (Ioi 0) := fun x hx =>
    (hasDerivAt_stepCost hp0 (ne_of_gt hx)).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (stepCost p c) (Ioc 0 b) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 b) (hcont.mono Ioc_subset_Ioi_self)
      fun x hx => ?_
    rw [interior_Ioc] at hx
    rw [hderiv x hx.1]
    have h1 : 0 < Real.exp (Real.log p⁻¹ * x) / x ^ 2 := by
      have := hx.1
      positivity
    have h2 : Real.log p⁻¹ * (x - b) < 0 := mul_neg_of_pos_of_neg hL (by linarith [hx.2])
    have h3 : 0 < x + b + c := by linarith [hx.1]
    exact mul_neg_of_pos_of_neg h1 (mul_neg_of_neg_of_pos h2 h3)
  have hmono : StrictMonoOn (stepCost p c) (Ici b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici b)
      (hcont.mono fun x hx => lt_of_lt_of_le hpos hx) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans hpos hx
    rw [hderiv x hx0]
    have h1 : 0 < Real.exp (Real.log p⁻¹ * x) / x ^ 2 := by positivity
    have h2 : 0 < Real.log p⁻¹ * (x - b) := mul_pos hL (by linarith [mem_Ioi.mp hx])
    have h3 : 0 < x + b + c := by linarith
    exact mul_pos h1 (mul_pos h2 h3)
  refine ⟨hpos, hsq, hanti, hmono, fun m hm => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hmb : (m : ℝ) ≤ b
    · have hfl : m ≤ ⌊b⌋₊ := Nat.le_floor hmb
      have hmax : max 1 ⌊b⌋₊ = ⌊b⌋₊ := max_eq_right (le_trans hm hfl)
      rw [hmax]
      refine min_le_of_left_le (hanti.antitoneOn ⟨by positivity, hmb⟩
        ⟨by exact_mod_cast lt_of_lt_of_le hm hfl, Nat.floor_le hpos.le⟩ ?_)
      exact_mod_cast hfl
    · have hmb' : b < m := lt_of_not_ge hmb
      have hce : ⌈b⌉₊ ≤ m := Nat.ceil_le.mpr hmb'.le
      refine min_le_of_right_le (hmono.monotoneOn (Nat.le_ceil b) (mem_Ici.mpr hmb'.le) ?_)
      exact_mod_cast hce
  · rw [Real.le_sqrt hpos.le (by positivity)]
    nlinarith
  · have h : √(c / Real.log p⁻¹) ≤ b + c / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    linarith
  · rw [eq_div_iff (by positivity)]
    have h2 : Real.log p⁻¹ * (b ^ 2 + c * b) = c := by
      rw [hsq]
      exact mul_div_cancel₀ c hL.ne'
    nlinarith [h2]
  · have h2 : Real.log p⁻¹ * (b ^ 2 + c * b) = c := by
      rw [hsq]
      exact mul_div_cancel₀ c hL.ne'
    have h3 : Real.log p⁻¹ * b * (b + c) = c := by nlinarith [h2]
    nlinarith [mul_pos hL hpos]
  · have h2 : Real.log p⁻¹ * (b ^ 2 + c * b) = c := by
      rw [hsq]
      exact mul_div_cancel₀ c hL.ne'
    have h3 : Real.log p⁻¹ * b ≤ 1 := by nlinarith [mul_pos hL hpos]
    rw [stepCost_eq hp0, ← div_eq_mul_inv, mul_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (by positivity)

end Cslib.MachineLearning.VerifiableRewards.BlockVerification
