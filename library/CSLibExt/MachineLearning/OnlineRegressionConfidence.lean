/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
import MathlibExt.Probability.Statistics.Sequential.Ville
import CSLibExt.MachineLearning.LinearBandit.SelfNormalized
import Mathlib.Probability.Moments.SubGaussian

/-! # A confidence set from any online predictor

Rounds are numbered `1, 2, …`. In round `t` a predictor gives a prediction `p_t` of an unknown
true mean `m_t` (for instance `m_t = f*(x_t)` for an unknown function `f*` and a point `x_t`), and
then the observation `y_t = m_t + ε_t` arrives, with a noise `ε_t`. The excess squared loss of the
predictions over the true means after `n` rounds is
`B_n = ∑_{t=1}^{n} ((p_t - y_t)² - (m_t - y_t)²)`.

* `sum_sq_sub_eq_excessLoss_add`: on any finite set of rounds,
  `∑ (p_t - m_t)² = B + 2 ∑ (p_t - m_t) ε_t`, with `B` the excess squared loss; and if
  `∑ (p_t - f_t)² ≤ r` and `∑ (p_t - g_t)² ≤ r`, then `∑ (f_t - g_t)² ≤ 4r`.
* `sum_sq_sub_le_two_mul_excessLoss_add`: on a probability space with a filtration
  `(𝓕_t)_{t ≥ 0}`, assume that `p_t - m_t` is `𝓕_{t-1}`-measurable, that `ε_t` is
  `𝓕_t`-measurable and that the noise is conditionally `σ`-sub-Gaussian: for every real `λ`,
  `e^{λ ε_t}` is integrable and `E[e^{λ ε_t} | 𝓕_{t-1}] ≤ e^{λ² σ² / 2}` almost surely. Then for
  every `δ > 0`, with probability at least `1 - δ`, `∑_{t=1}^{n} (p_t - m_t)² ≤
  2 B_n + 8 σ² log(1/δ)` for every `n` at once; and the same holds with `B_n` replaced by any
  `β_n` such that, almost surely, `B_n ≤ β_n` for every `n`. Any real `σ` is allowed, `σ = 0`
  included; for `δ ≥ 1` the statement says nothing.

**Reading: a confidence set from a regret bound.** To act under uncertainty, for instance in a
bandit problem, one needs a set that contains the unknown mean reward function with high
probability. Suppose that a program predicts the rewards one after the other, seeing only the past
observations, and that its excess squared loss against the true function is at most a known `β_n`,
for instance by a regret bound against all the functions of a class that contains the true one.
Under the predictability and noise assumptions above, with probability at least `1 - δ`, the true
function `f*` belongs at all times `n` to `C_n = {f : ∑_{t=1}^{n} (p_t - f(x_t))² ≤ 2 β_n + 8 σ²
log(1/δ)}`. Two members of `C_n` differ by at most `4 (2 β_n + 8 σ² log(1/δ))` in `∑_{t=1}^{n}
(f(x_t) - g(x_t))²`. The bound is about the points visited, `x_1, …, x_n`, not about new points. The
bound `β_n` may be random, but it must be known to compute the set.

With `z_t = p_t - m_t` and `λ = 1/(2σ²)` for `σ ≠ 0`, the process
`exp(λ ∑_{t=1}^{n} z_t ε_t - λ² σ² ∑_{t=1}^{n} z_t² / 2)` is a nonnegative supermartingale equal
to `1` at time `0`. Ville's maximal inequality gives, with probability at least `1 - δ`,
`∑_{t=1}^{n} z_t ε_t ≤ ∑_{t=1}^{n} z_t² / 4 + 2 σ² log(1/δ)` for every `n`, and the identity gives
the bound. The one-step bound uses the noise condition with the multiplier `λ z_t`, which is known
before the round, through `lintegral_mul_exp_le_of_setIntegral` of the module of the
self-normalized bound. For `σ = 0` the noise vanishes almost surely and `∑ z_t² = B_n ≥ 0`.

## References

* Y. Abbasi-Yadkori, D. Pál and Cs. Szepesvári, *Online-to-confidence-set conversions and
  application to sparse stochastic bandits*, Proceedings of the Fifteenth International Conference
  on Artificial Intelligence and Statistics (AISTATS), 2012, Theorem 1 and its proof, Section 3 (not
  read; unverified)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace CSLibExt.MachineLearning.OnlineRegressionConfidence

/-- **The total squared distance of the predictions to the true means is the excess squared loss
plus twice the sum of the signed errors (prediction minus mean) times the noise; two functions
within $\sqrt r$ of the predictions are within $2\sqrt r$ of each other, distances being square
roots of sums of squares over the rounds.** Let $s$ be a finite set of rounds and, for each round $t
\in s$, let $p_t$, $m_t$ and $\varepsilon_t$ be real numbers and $y_t = m_t + \varepsilon_t$: a
prediction, a true mean, a noise and an observation.

1. $\sum_{t \in s} (p_t - m_t)^2 = \sum_{t \in s} \big((p_t - y_t)^2 - (m_t -
  y_t)^2\big) + 2 \sum_{t \in s} (p_t - m_t)\,\varepsilon_t$.
2. For real numbers $f_t$, $g_t$ ($t \in s$) and $r$: if $\sum_{t \in s} (p_t - f_t)^2 \le r$ and
  $\sum_{t \in s} (p_t - g_t)^2 \le r$, then $\sum_{t \in s} (f_t - g_t)^2 \le 4r$.

The first sum on the right of item 1 is the excess squared loss of the predictions over the true
means. In item 2, $f_t$ and $g_t$ are typically the values of two functions at the point of round
$t$.

Source: item 1 is the identity in the proof of Theorem 1 of Y. Abbasi-Yadkori, D. Pál and Cs.
Szepesvári, *Online-to-confidence-set conversions and application to sparse stochastic bandits*,
AISTATS 2012, Section 3, display before equation (3) (not read; unverified). Derived here: item 2,
from the Euclidean triangle inequality, with its proof. -/
theorem sum_sq_sub_eq_excessLoss_add {ι : Type*} (s : Finset ι) (p m ε y : ι → ℝ)
    (hy : ∀ t, y t = m t + ε t) :
    ∑ t ∈ s, (p t - m t) ^ 2 =
      ∑ t ∈ s, ((p t - y t) ^ 2 - (m t - y t) ^ 2) + 2 * ∑ t ∈ s, (p t - m t) * ε t ∧
    ∀ (f g : ι → ℝ) (r : ℝ), ∑ t ∈ s, (p t - f t) ^ 2 ≤ r → ∑ t ∈ s, (p t - g t) ^ 2 ≤ r →
      ∑ t ∈ s, (f t - g t) ^ 2 ≤ 4 * r := by
  refine ⟨?_, fun f g r hf hg ↦ ?_⟩
  · rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [hy t]
    ring
  · -- `(f - g)² ≤ 2 (p - f)² + 2 (p - g)²`.
    calc ∑ t ∈ s, (f t - g t) ^ 2 ≤ ∑ t ∈ s, (2 * (p t - f t) ^ 2 + 2 * (p t - g t) ^ 2) :=
          sum_le_sum fun t _ ↦ by nlinarith [sq_nonneg (2 * p t - f t - g t)]
      _ = 2 * ∑ t ∈ s, (p t - f t) ^ 2 + 2 * ∑ t ∈ s, (p t - g t) ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ 4 * r := by linarith

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

-- The process `exp (∑_{t = 1}^{n} (Λ_t η_t - Λ_t² / 2))`, for multipliers `Λ_t` known before
-- round `t` and noises `η_t` with `∫_B e^{α η_t} ≤ e^{α²/2} μ(B)` for every event `B` known
-- before round `t`, is a supermartingale.
private theorem supermartingale_exp_sum [IsProbabilityMeasure μ] (𝓕 : Filtration ℕ m0)
    {Λ η : ℕ → Ω → ℝ} (hΛ : ∀ t, Measurable[𝓕 t] (Λ (t + 1)))
    (hη : ∀ t, Measurable[𝓕 (t + 1)] (η (t + 1)))
    (hint : ∀ t, ∀ α : ℝ, Integrable (fun ω ↦ Real.exp (α * η (t + 1) ω)) μ)
    (hsub : ∀ t, ∀ α : ℝ, ∀ B, MeasurableSet[𝓕 t] B →
      ∫ ω in B, Real.exp (α * η (t + 1) ω) ∂μ ≤ Real.exp (α ^ 2 / 2) * μ.real B) :
    Supermartingale
      (fun n ω ↦ Real.exp (∑ t ∈ Icc 1 n, (Λ t ω * η t ω - Λ t ω ^ 2 / 2))) 𝓕 μ := by
  set M : ℕ → Ω → ℝ := fun n ω ↦ Real.exp (∑ t ∈ Icc 1 n, (Λ t ω * η t ω - Λ t ω ^ 2 / 2))
    with hM
  have hMpos : ∀ n ω, 0 < M n ω := fun n ω ↦ Real.exp_pos _
  have hmeasM : ∀ n, Measurable[𝓕 n] (M n) := by
    intro n
    refine Real.measurable_exp.comp (Finset.measurable_sum _ fun t ht ↦ ?_)
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by have := (mem_Icc.1 ht).1; omega⟩
    have hs : s + 1 ≤ n := (mem_Icc.1 ht).2
    have h1 : Measurable[𝓕 n] (Λ (s + 1)) := (hΛ s).mono (𝓕.mono (by omega)) le_rfl
    have h2 : Measurable[𝓕 n] (η (s + 1)) := (hη s).mono (𝓕.mono hs) le_rfl
    exact (h1.mul h2).sub ((h1.pow_const 2).div_const 2)
  have hstep : ∀ n ω, M (n + 1) ω =
      M n ω * Real.exp (Λ (n + 1) ω * η (n + 1) ω - Λ (n + 1) ω ^ 2 / 2) := by
    intro n ω
    simp only [hM]
    rw [sum_Icc_succ_top (by omega), Real.exp_add]
  -- One step: `∫⁻_B M_{n+1} ≤ ∫⁻_B M_n` for the events `B` known at time `n`.
  have hset : ∀ n B, MeasurableSet[𝓕 n] B →
      ∫⁻ ω in B, ENNReal.ofReal (M (n + 1) ω) ∂μ ≤ ∫⁻ ω in B, ENNReal.ofReal (M n ω) ∂μ := by
    intro n B hB
    have hle : 𝓕 n ≤ m0 := 𝓕.le n
    set Z : Ω → ℝ≥0∞ := B.indicator fun ω ↦ ENNReal.ofReal (M n ω) with hZ
    have hZm : Measurable[𝓕 n] Z := (ENNReal.measurable_ofReal.comp (hmeasM n)).indicator hB
    have hηm : Measurable (η (n + 1)) := (hη n).mono (𝓕.le (n + 1)) le_rfl
    have key := Cslib.MachineLearning.LinearBandit.lintegral_mul_exp_le_of_setIntegral hle hηm
      (hint n) (hsub n) (hΛ n) hZm
    rw [← lintegral_indicator (hle B hB), ← lintegral_indicator (hle B hB)]
    calc ∫⁻ ω, B.indicator (fun ω ↦ ENNReal.ofReal (M (n + 1) ω)) ω ∂μ
        = ∫⁻ ω, Z ω * ENNReal.ofReal
            (Real.exp (Λ (n + 1) ω * η (n + 1) ω - Λ (n + 1) ω ^ 2 / 2)) ∂μ := by
          refine lintegral_congr fun ω ↦ ?_
          by_cases hω : ω ∈ B
          · simp only [hZ, Set.indicator_of_mem hω, hstep, ENNReal.ofReal_mul (hMpos n ω).le]
          · simp [hZ, Set.indicator_of_notMem hω]
      _ ≤ ∫⁻ ω, Z ω ∂μ := key
  have hone : ∀ n, ∫⁻ ω, ENNReal.ofReal (M n ω) ∂μ ≤ 1 := by
    intro n
    induction n with
    | zero => simp [hM, measure_univ]
    | succ n ih =>
      have h := hset n Set.univ (MeasurableSet.univ (m := 𝓕 n))
      simp only [Measure.restrict_univ] at h
      exact h.trans ih
  have hmeas : ∀ n, Measurable (M n) := fun n ↦ (hmeasM n).mono (𝓕.le n) le_rfl
  have hnn : ∀ n, 0 ≤ᵐ[μ] M n := fun n ↦ ae_of_all _ fun ω ↦ (hMpos n ω).le
  have hint' : ∀ n, Integrable (M n) μ := fun n ↦
    ⟨(hmeas n).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hnn n)).2
      ((hone n).trans_lt ENNReal.one_lt_top)⟩
  refine supermartingale_of_setIntegral_succ_le
    (fun n ↦ (hmeasM n).stronglyMeasurable) hint' fun n B hB ↦ ?_
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae (hnn (n + 1)))
      (hmeas (n + 1)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae (hnn n)) (hmeas n).aestronglyMeasurable]
  refine ENNReal.toReal_mono ?_ (hset n B hB)
  exact ((setLIntegral_le_lintegral B _).trans (hone n)).trans_lt ENNReal.one_lt_top |>.ne

/-- **For adapted conditionally $\sigma$-sub-Gaussian noise and predictable differences between
predictions and true means, for every $\delta > 0$, with probability at least $1 - \delta$ the total
squared distance to the means is at most $2B_n + 8\sigma^2 \log(1/\delta)$ at all times $n$, where
$B_n$ is the excess squared loss. For each fixed sequence $\beta_n$ that almost surely bounds $B_n$
from above at all times, the same probability bound holds with $\beta_n$ in place of $B_n$.** Let
$(\Omega, P)$ be a probability space with a filtration $(\mathcal F_t)_{t \ge 0}$, where $\mathcal
F_t$ is the information after round $t$ and the rounds are $1, 2, \dots$. Let $\sigma$ and $\delta >
0$ be real numbers. For each round $t \ge 1$ let $p_t$, $m_t$ and $\varepsilon_t$ be real random
variables, a prediction, a true mean and a noise, and let $y_t = m_t + \varepsilon_t$ be the
observation. Assume that the difference $p_t - m_t$ is $\mathcal F_{t-1}$-measurable (known before
round $t$, for instance when $p_t$ and $m_t$ both are), that $\varepsilon_t$ is $\mathcal
F_t$-measurable, and that the noise is conditionally $\sigma$-sub-Gaussian: for every real
$\lambda$, the function $e^{\lambda \varepsilon_t}$ is integrable and $\mathbb{E}[e^{\lambda
\varepsilon_t} \mid \mathcal F_{t-1}] \le e^{\lambda^2 \sigma^2 / 2}$ almost surely. Write $B_n =
\sum_{t=1}^{n} \big((p_t - y_t)^2 - (m_t - y_t)^2\big)$ for the excess squared loss of the
predictions over the true means after $n$ rounds.

1. With probability at least $1 - \delta$, for every $n \ge 0$,
  $\sum_{t=1}^{n} (p_t - m_t)^2 \le 2B_n + 8\sigma^2 \log(1/\delta)$.
2. Let $\beta_0, \beta_1, \dots$ be real functions on $\Omega$ such that, almost surely,
  $B_n \le \beta_n$ for every $n$. Then with probability at least $1 - \delta$, for every $n \ge 0$,
  $\sum_{t=1}^{n} (p_t - m_t)^2 \le 2\beta_n + 8\sigma^2 \log(1/\delta)$.

Here $\log$ is the natural logarithm, and each probability is that of the set of outcomes at which
the inequality holds for every $n$. For $\delta \ge 1$ the statements say nothing; for
$\sigma = 0$ the bounds read $2B_n$ and $2\beta_n$. When $m_t = f^*(x_t)$ for an unknown function
$f^*$ and points $x_t$, item 2 says that with probability at least $1 - \delta$ the function $f^*$
belongs at all times $n$ to the set of the functions $f$ with
$\sum_{t=1}^{n} (p_t - f(x_t))^2 \le 2\beta_n + 8\sigma^2 \log(1/\delta)$.

Source: turning a bound on the excess squared loss of an online predictor into a confidence set that
holds at all times with probability at least $1 - \delta$ is from Y. Abbasi-Yadkori, D. Pál and Cs.
Szepesvári, *Online-to-confidence-set conversions and application to sparse stochastic bandits*,
AISTATS 2012 (not read; unverified); the bound of its Theorem 1, Section 3, has other constants, a
logarithmic term in $B_n$ and the condition $\delta \le 1/4$. Derived here, with their proofs: the
bounds in this form, with the constants $2$ and $8$. -/
theorem sum_sq_sub_le_two_mul_excessLoss_add [IsProbabilityMeasure μ] (𝓕 : Filtration ℕ m0)
    {σ δ : ℝ} (hδ : 0 < δ) {p m ε y : ℕ → Ω → ℝ} (hy : ∀ t ω, y t ω = m t ω + ε t ω)
    (hpm : ∀ t, Measurable[𝓕 t] fun ω ↦ p (t + 1) ω - m (t + 1) ω)
    (hε : ∀ t, Measurable[𝓕 (t + 1)] (ε (t + 1)))
    (hsg : ∀ t, ∀ l : ℝ, Integrable (fun ω ↦ Real.exp (l * ε (t + 1) ω)) μ ∧
      μ[fun ω ↦ Real.exp (l * ε (t + 1) ω) | 𝓕 t] ≤ᵐ[μ] fun _ ↦ Real.exp (l ^ 2 * σ ^ 2 / 2)) :
    1 - δ ≤ μ.real {ω | ∀ n, ∑ t ∈ Icc 1 n, (p t ω - m t ω) ^ 2 ≤
      2 * ∑ t ∈ Icc 1 n, ((p t ω - y t ω) ^ 2 - (m t ω - y t ω) ^ 2) +
        8 * σ ^ 2 * Real.log (1 / δ)} ∧
    ∀ β : ℕ → Ω → ℝ, (∀ᵐ ω ∂μ, ∀ n,
        ∑ t ∈ Icc 1 n, ((p t ω - y t ω) ^ 2 - (m t ω - y t ω) ^ 2) ≤ β n ω) →
      1 - δ ≤ μ.real {ω | ∀ n, ∑ t ∈ Icc 1 n, (p t ω - m t ω) ^ 2 ≤
        2 * β n ω + 8 * σ ^ 2 * Real.log (1 / δ)} := by
  set c := 8 * σ ^ 2 * Real.log (1 / δ) with hc
  set E := {ω | ∀ n, ∑ t ∈ Icc 1 n, (p t ω - m t ω) ^ 2 ≤
    2 * ∑ t ∈ Icc 1 n, ((p t ω - y t ω) ^ 2 - (m t ω - y t ω) ^ 2) + c} with hE
  -- The identity at every outcome and time.
  have hid : ∀ n ω, ∑ t ∈ Icc 1 n, (p t ω - m t ω) ^ 2 =
      ∑ t ∈ Icc 1 n, ((p t ω - y t ω) ^ 2 - (m t ω - y t ω) ^ 2) +
        2 * ∑ t ∈ Icc 1 n, (p t ω - m t ω) * ε t ω := fun n ω ↦
    (sum_sq_sub_eq_excessLoss_add (Icc 1 n) (fun t ↦ p t ω) (fun t ↦ m t ω) (fun t ↦ ε t ω)
      (fun t ↦ y t ω) fun t ↦ hy t ω).1
  -- `μ.real E ≥ 1 - μ.real Eᶜ`, without measurability of `E`.
  have hcompl : 1 ≤ μ.real E + μ.real Eᶜ := by
    have h := measure_univ_le_add_compl (μ := μ) E
    rw [measure_univ] at h
    have h' := ENNReal.toReal_mono (by finiteness) h
    rwa [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h'
  have hmain : 1 - δ ≤ μ.real E := by
    rcases eq_or_ne σ 0 with hσ | hσ
    · -- `σ = 0`: the noise vanishes almost surely, and the excess loss is the squared distance.
      subst hσ
      have hzero : ∀ t, ε (t + 1) =ᵐ[μ] 0 := by
        intro t
        refine HasSubgaussianMGF.ae_eq_zero_of_hasSubgaussianMGF_zero
          ⟨fun l ↦ (hsg t l).1, fun l ↦ ?_⟩
        rw [mgf, ← integral_condExp (𝓕.le t)]
        calc ∫ ω, (μ[fun ω ↦ Real.exp (l * ε (t + 1) ω) | 𝓕 t]) ω ∂μ
            ≤ ∫ _ω, Real.exp (l ^ 2 * 0 ^ 2 / 2) ∂μ :=
              integral_mono_ae integrable_condExp (integrable_const _) (hsg t l).2
          _ = Real.exp ((0 : NNReal) * l ^ 2 / 2) := by simp
      have hall : ∀ᵐ ω ∂μ, ∀ t, ε (t + 1) ω = 0 :=
        ae_all_iff.2 fun t ↦ (hzero t).mono fun ω h ↦ h
      have hEae : ∀ᵐ ω ∂μ, ω ∈ E := by
        filter_upwards [hall] with ω hω
        intro n
        have hS : ∑ t ∈ Icc 1 n, (p t ω - m t ω) * ε t ω = 0 := by
          refine sum_eq_zero fun t ht ↦ ?_
          obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by have := (mem_Icc.1 ht).1; omega⟩
          rw [hω s, mul_zero]
        have hQ : 0 ≤ ∑ t ∈ Icc 1 n, (p t ω - m t ω) ^ 2 := sum_nonneg fun t _ ↦ sq_nonneg _
        have := hid n ω
        rw [hS, mul_zero, add_zero] at this
        have hc0 : c = 0 := by simp [hc]
        rw [hc0, add_zero]
        linarith
      have h0 : μ.real Eᶜ = 0 := by
        rw [measureReal_def, show Eᶜ = {ω | ¬ ω ∈ E} from rfl, ae_iff.1 hEae,
          ENNReal.toReal_zero]
      linarith
    · -- `σ ≠ 0`: the process `exp (λ S_n - λ² σ² Q_n / 2)` with `λ = 1 / (2 σ²)`.
      have hσ2 : 0 < σ ^ 2 := by positivity
      set η : ℕ → Ω → ℝ := fun t ω ↦ ε t ω / σ with hη_def
      set Λ : ℕ → Ω → ℝ := fun t ω ↦ (p t ω - m t ω) / (2 * σ) with hΛ_def
      have hΛm : ∀ t, Measurable[𝓕 t] (Λ (t + 1)) := fun t ↦ (hpm t).div_const _
      have hηm : ∀ t, Measurable[𝓕 (t + 1)] (η (t + 1)) := fun t ↦ (hε t).div_const _
      have hint : ∀ t, ∀ α : ℝ, Integrable (fun ω ↦ Real.exp (α * η (t + 1) ω)) μ := by
        intro t α
        refine ((hsg t (α / σ)).1).congr (ae_of_all _ fun ω ↦ ?_)
        simp only [hη_def]
        ring_nf
      have hsub : ∀ t, ∀ α : ℝ, ∀ B, MeasurableSet[𝓕 t] B →
          ∫ ω in B, Real.exp (α * η (t + 1) ω) ∂μ ≤ Real.exp (α ^ 2 / 2) * μ.real B := by
        intro t α B hB
        have heq : (fun ω ↦ Real.exp (α * η (t + 1) ω)) =
            fun ω ↦ Real.exp (α / σ * ε (t + 1) ω) := by
          funext ω
          simp only [hη_def]
          ring_nf
        rw [heq, ← setIntegral_condExp (𝓕.le t) (hsg t (α / σ)).1 hB]
        calc ∫ ω in B, (μ[fun ω ↦ Real.exp (α / σ * ε (t + 1) ω) | 𝓕 t]) ω ∂μ
            ≤ ∫ _ω in B, Real.exp ((α / σ) ^ 2 * σ ^ 2 / 2) ∂μ :=
              setIntegral_mono_ae_restrict integrable_condExp.integrableOn
                (integrable_const _).integrableOn (ae_restrict_of_ae (hsg t (α / σ)).2)
          _ = Real.exp (α ^ 2 / 2) * μ.real B := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
            congr 2
            field_simp
      have hsup := supermartingale_exp_sum 𝓕 hΛm hηm hint hsub
      have hville := hsup.ville_maximal_ineq (fun n ω ↦ (Real.exp_pos _).le) (one_div_pos.2 hδ)
      simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, sum_empty, Real.exp_zero,
        integral_const, probReal_univ, smul_eq_mul, mul_one] at hville
      -- Outside `E` the process reaches `1 / δ`.
      have hsubset : Eᶜ ⊆ {ω | ∃ n, 1 / δ ≤
          Real.exp (∑ t ∈ Icc 1 n, (Λ t ω * η t ω - Λ t ω ^ 2 / 2))} := by
        intro ω hω
        simp only [hE, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
        obtain ⟨n, hn⟩ := hω
        refine ⟨n, ?_⟩
        have hterm : ∀ t, Λ t ω * η t ω - Λ t ω ^ 2 / 2 =
            (4 * ((p t ω - m t ω) * ε t ω) - (p t ω - m t ω) ^ 2) / (8 * σ ^ 2) := fun t ↦ by
          simp only [hΛ_def, hη_def]
          field_simp
          ring
        rw [sum_congr rfl fun t _ ↦ hterm t, ← sum_div, sum_sub_distrib, ← mul_sum]
        have := hid n ω
        have hlog : Real.log (1 / δ) < (4 * ∑ t ∈ Icc 1 n, (p t ω - m t ω) * ε t ω -
            ∑ t ∈ Icc 1 n, (p t ω - m t ω) ^ 2) / (8 * σ ^ 2) := by
          rw [lt_div_iff₀ (by positivity)]
          simp only [hc] at hn
          nlinarith
        rw [← Real.exp_log (one_div_pos.2 hδ)]
        exact Real.exp_le_exp.2 hlog.le
      have h2 : μ.real Eᶜ ≤ δ := by
        refine (measureReal_mono hsubset).trans ?_
        rw [one_div, inv_mul_le_iff₀ hδ, mul_one] at hville
        simpa only [one_div] using hville
      linarith
  refine ⟨hmain, fun β hβ ↦ ?_⟩
  set Gβ := {ω | ∀ n, ∑ t ∈ Icc 1 n, ((p t ω - y t ω) ^ 2 - (m t ω - y t ω) ^ 2) ≤ β n ω}
    with hGβ
  have hG : μ Gβᶜ = 0 := by
    rw [hGβ, Set.compl_ofPred]
    exact ae_iff.1 hβ
  have hsub : E ∩ Gβ ⊆ {ω | ∀ n, ∑ t ∈ Icc 1 n, (p t ω - m t ω) ^ 2 ≤
      2 * β n ω + 8 * σ ^ 2 * Real.log (1 / δ)} := fun ω ⟨h1, h2⟩ n ↦ by
    have := h1 n
    have := h2 n
    simp only [hc] at *
    linarith
  calc 1 - δ ≤ μ.real E := hmain
    _ = μ.real (E ∩ Gβ) := by rw [measureReal_def, measureReal_def, measure_inter_conull hG]
    _ ≤ _ := measureReal_mono hsub

end CSLibExt.MachineLearning.OnlineRegressionConfidence
