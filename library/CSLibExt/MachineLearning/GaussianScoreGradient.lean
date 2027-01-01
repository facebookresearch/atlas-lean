/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.SteinLemma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The score-function gradient of a quadratic reward under a Gaussian policy

An agent takes one decision, a real action, by a Gaussian policy: the action $A$ has mean $\mu$ and
variance $\sigma^2 > 0$, the exploration noise. It follows the score-function estimate $G_b = (R -
b)(A - \mu)/\sigma^2$ of the derivative of the mean reward with respect to $\mu$, where $R$ is the
reward and $b$ a baseline. Does this estimate explode when the policy becomes nearly deterministic?
For $R=f(A)+\xi$ with fixed quadratic $f(x) = f_0 + g (x - \mu) - (k/2)(x - \mu)^2$ and
square-integrable noise $\xi$ independent of the action, with mean $0$ and variance $\tau^2$, the
variance of the estimate is computed exactly.

## Results

* `scoreEstimate_unbiased`: for every baseline, $\mathbb{E}\, G_b = g$, the derivative of the mean
  reward; the noise needs only to be integrable, independent of the action and of mean $0$.
* `variance_scoreEstimate`:
  $\mathrm{Var}\, G_b = (\tau^2 + (b - b^*)^2)/\sigma^2 + 2g^2 + (3/2)k^2\sigma^2$ with
  $b^* = f_0 - (3/2)k\sigma^2$, for a noise of variance $\tau^2$ independent of the action.
* `bestBaseline_spec`: $b^*$ is the only baseline of least variance; with the mean reward
  $f_0 - (1/2)k\sigma^2$ as baseline the variance is larger by $k^2\sigma^2$.
* `best_exploration_noise`: with the best baseline the variance is at least
  $2g^2 + \sqrt{6}\, |\tau||k|$, with equality exactly at $\sigma^2 = \sqrt{2/3}\, |\tau|/|k|$ when
  $k \ne 0$.

Two terms are divided by $\sigma^2$: the noise term $\tau^2/\sigma^2$ and the baseline term $(b -
b^*)^2/\sigma^2$. The slope gives the term $2g^2$, which does not depend on $\sigma$, and without
noise and with the best baseline the variance is $2g^2 + (3/2)k^2\sigma^2$. The curvature term
$(3/2)k^2\sigma^2$ grows with the exploration variance when $k \ne 0$ and vanishes when $k=0$. For
$k \ne 0$ the best baseline is not the mean reward, and for $k, \tau \ne 0$ the exploration variance
that minimizes the variance balances the noise of the reward against the curvature.

## Implementation notes

The action is given with its Gaussian law directly, `HasLaw A (gaussianReal μ v) P` with the
variance `v = σ²`, and the noise by its integrability, its mean, its second moment and its
independence from the action. `quadReward f₀ g k μ` is the reward, `scoreEstimate f₀ g k μ v b a x`
is $(f(a) + x - b)(a - \mu)/v$, and `bestBaseline f₀ k v` is $b^*$. The moments
$\mathbb{E}(A - \mu)^n$ up to $n = 6$, namely $0, \sigma^2, 0, 3\sigma^4, 0, 15\sigma^6$, come from
the library's Stein lemma, which gives
$\mathbb{E}(A - \mu)^{n+2} = (n+1)\sigma^2\, \mathbb{E}(A - \mu)^n$; the expectations that involve
the noise factor by independence.

## References

* R. J. Williams, *Simple Statistical Gradient-Following Algorithms for Connectionist Reinforcement
  Learning*, Machine Learning 8 (1992), 229–256, Theorem 1 in Section 4 and equations (12)–(13) in
  Section 6 (not read; unverified).
* C. M. Stein, *Estimation of the mean of a multivariate normal distribution*, Ann. Statist. 9
  (1981), 1135–1151 (not read; unverified).
* Art B. Owen, *Monte Carlo Theory, Methods and Examples*, 2013, chapter 8, §8.9, p. 29 (not read;
  unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.GaussianScoreGradient

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-! ### Definitions -/

/-- **Quadratic reward around a point.** For real numbers $f_0$, $g$, $k$, $\mu$ and $x$, $f(x) =
f_0 + g (x - \mu) - (k/2)(x - \mu)^2$: the value $f_0$, the slope $g$ and the second derivative $-k$
at $\mu$.

Source: introduced here as notation. -/
noncomputable def quadReward (f₀ g k μ x : ℝ) : ℝ :=
  f₀ + g * (x - μ) - k / 2 * (x - μ) ^ 2

/-- **Score-function estimate for a quadratic reward and a Gaussian policy.** For real numbers
$f_0$, $g$, $k$ and $\mu$, a nonnegative real $v$, a baseline $b$, an action $a$ and a noise $\xi$,
with $f(x) = f_0 + g (x - \mu) - (k/2)(x - \mu)^2$, the estimate is $(f(a) + \xi - b)(a - \mu)/v$,
read as $0$ when $v = 0$.

Source: the score-function estimate with a baseline of R. J. Williams, *Simple Statistical
Gradient-Following Algorithms for Connectionist Reinforcement Learning*, Machine Learning 8 (1992),
229–256, equations (12)–(13) in Section 6 for a Gaussian unit (not read; unverified), for a Gaussian
policy of mean $\mu$ and variance $v$. -/
noncomputable def scoreEstimate (f₀ g k μ : ℝ) (v : ℝ≥0) (b a ξ : ℝ) : ℝ :=
  (quadReward f₀ g k μ a + ξ - b) * (a - μ) / v

/-- **Baseline of least variance for a quadratic reward and a Gaussian policy.** For real numbers
$f_0$ and $k$ and a nonnegative real $v$, $b^* = f_0 - (3/2) k v$.

Source: introduced here as notation. -/
noncomputable def bestBaseline (f₀ k : ℝ) (v : ℝ≥0) : ℝ :=
  f₀ - 3 / 2 * k * v

/-! ### Central moments of a Gaussian law -/

section Moments

variable (m : ℝ) (v : ℝ≥0)

-- Every power of `x - m` is integrable under `N(m, v)`, and the moments satisfy
-- `E (X - m)^(n+2) = (n + 1) v E (X - m)^n`, by Stein's lemma.
private lemma moments (n : ℕ) :
    Integrable (fun x => (x - m) ^ n) (gaussianReal m v) ∧
    Integrable (fun x => (x - m) ^ (n + 1)) (gaussianReal m v) ∧
    ∫ x, (x - m) ^ (n + 2) ∂gaussianReal m v =
      (n + 1) * v * ∫ x, (x - m) ^ n ∂gaussianReal m v := by
  induction n with
  | zero =>
    have h := integrable_and_integral_sub_mul_gaussianReal m v (g := fun x => x - m)
      (g' := fun _ => 1) (fun x => (hasDerivAt_id x).sub_const m) (integrable_const 1)
    have h1 := integrable_and_integral_sub_mul_gaussianReal m v (g := fun _ => (1 : ℝ))
      (g' := fun _ => 0) (fun x => hasDerivAt_const x 1) (integrable_const 0)
    refine ⟨by simp, ?_, ?_⟩
    · simpa using h1.1
    · have e : (fun x => (x - m) ^ (0 + 2)) = fun x => (x - m) * (x - m) := by
        funext x; ring
      rw [e, h.2]
      simp
  | succ n ih =>
    have hd : ∀ x, HasDerivAt (fun x => (x - m) ^ (n + 2)) (((n : ℝ) + 2) * (x - m) ^ (n + 1)) x :=
      fun x => by
        have := ((hasDerivAt_id x).sub_const m).fun_pow (n + 2)
        simp only [id_eq, show n + 2 - 1 = n + 1 by omega, mul_one] at this
        convert this using 1
        push_cast
        ring
    have hint : Integrable (fun x => ((n : ℝ) + 2) * (x - m) ^ (n + 1)) (gaussianReal m v) :=
      ih.2.1.const_mul _
    have h := integrable_and_integral_sub_mul_gaussianReal m v hd hint
    refine ⟨ih.2.1, ?_, ?_⟩
    · have e : (fun x => (x - m) ^ (n + 1 + 1)) = fun x => (x - m) * (x - m) ^ (n + 1) := by
        funext x; ring
      rw [e]
      have hd' : ∀ x, HasDerivAt (fun x => (x - m) ^ (n + 1))
          (((n : ℝ) + 1) * (x - m) ^ n) x := fun x => by
        have := ((hasDerivAt_id x).sub_const m).fun_pow (n + 1)
        simp only [id_eq, Nat.add_sub_cancel, mul_one] at this
        convert this using 1
        push_cast
        ring
      exact (integrable_and_integral_sub_mul_gaussianReal m v hd' (ih.1.const_mul _)).1
    · have hd2 : ∀ x, HasDerivAt (fun x => (x - m) ^ (n + 2))
          (((n : ℝ) + 2) * (x - m) ^ (n + 1)) x := hd
      have e : (fun x => (x - m) ^ (n + 1 + 2)) = fun x => (x - m) * (x - m) ^ (n + 2) := by
        funext x; ring
      rw [e, h.2, integral_const_mul]
      push_cast
      ring

private lemma integrable_pow (n : ℕ) : Integrable (fun x => (x - m) ^ n) (gaussianReal m v) :=
  (moments m v n).1

private lemma moment_zero : ∫ x, (x - m) ^ 0 ∂gaussianReal m v = 1 := by simp

private lemma moment_one : ∫ x, (x - m) ^ 1 ∂gaussianReal m v = 0 := by
  have h := integrable_and_integral_sub_mul_gaussianReal m v (g := fun _ => (1 : ℝ))
    (g' := fun _ => 0) (fun x => hasDerivAt_const x 1) (integrable_const 0)
  simpa using h.2

private lemma moment_two : ∫ x, (x - m) ^ 2 ∂gaussianReal m v = v := by
  rw [(moments m v 0).2.2, moment_zero]; push_cast; ring

private lemma moment_three : ∫ x, (x - m) ^ 3 ∂gaussianReal m v = 0 := by
  rw [(moments m v 1).2.2, moment_one]; ring

private lemma moment_four : ∫ x, (x - m) ^ 4 ∂gaussianReal m v = 3 * v ^ 2 := by
  rw [(moments m v 2).2.2, moment_two]; push_cast; ring

private lemma moment_five : ∫ x, (x - m) ^ 5 ∂gaussianReal m v = 0 := by
  rw [(moments m v 3).2.2, moment_three]; ring

private lemma moment_six : ∫ x, (x - m) ^ 6 ∂gaussianReal m v = 15 * v ^ 3 := by
  rw [(moments m v 4).2.2, moment_four]; push_cast; ring

-- The mean of a polynomial of degree six in `x - m` under `N(m, v)`.
private lemma integral_poly (c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    ∫ x, (c₀ + c₁ * (x - m) + c₂ * (x - m) ^ 2 + c₃ * (x - m) ^ 3 + c₄ * (x - m) ^ 4 +
      c₅ * (x - m) ^ 5 + c₆ * (x - m) ^ 6) ∂gaussianReal m v =
    c₀ + c₂ * v + c₄ * (3 * v ^ 2) + c₆ * (15 * v ^ 3) := by
  have hI : ∀ (c : ℝ) (n : ℕ), Integrable (fun x => c * (x - m) ^ n) (gaussianReal m v) :=
    fun c n => (integrable_pow m v n).const_mul c
  have h1 : Integrable (fun x => c₁ * (x - m)) (gaussianReal m v) := by
    simpa using hI c₁ 1
  rw [integral_add (by fun_prop) (hI c₆ 6), integral_add (by fun_prop) (hI c₅ 5),
    integral_add (by fun_prop) (hI c₄ 4), integral_add (by fun_prop) (hI c₃ 3),
    integral_add (by fun_prop) (hI c₂ 2), integral_add (integrable_const c₀) h1]
  simp only [integral_const, probReal_univ, smul_eq_mul, integral_const_mul]
  have m1 := moment_one m v
  simp only [pow_one] at m1
  rw [m1, moment_two, moment_three, moment_four, moment_five, moment_six]
  ring

-- Every polynomial of degree six in `x - m` is integrable under `N(m, v)`.
private lemma integrable_poly (c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    Integrable (fun x => c₀ + c₁ * (x - m) + c₂ * (x - m) ^ 2 + c₃ * (x - m) ^ 3 +
      c₄ * (x - m) ^ 4 + c₅ * (x - m) ^ 5 + c₆ * (x - m) ^ 6) (gaussianReal m v) := by
  have hI : ∀ (c : ℝ) (n : ℕ), Integrable (fun x => c * (x - m) ^ n) (gaussianReal m v) :=
    fun c n => (integrable_pow m v n).const_mul c
  have h1 : Integrable (fun x => c₁ * (x - m)) (gaussianReal m v) := by
    simpa using hI c₁ 1
  exact ((((((integrable_const c₀).add h1).add (hI c₂ 2)).add (hI c₃ 3)).add (hI c₄ 4)).add
    (hI c₅ 5)).add (hI c₆ 6)

end Moments

/-! ### The estimate as a function of the action and the noise -/

section Estimate

-- The part of the estimate that does not involve the noise.
private noncomputable def pPart (f₀ g k μ : ℝ) (v : ℝ≥0) (b a : ℝ) : ℝ :=
  ((f₀ - b) * (a - μ) + g * (a - μ) ^ 2 - k / 2 * (a - μ) ^ 3) / v

-- The factor of the noise in the estimate.
private noncomputable def qPart (μ : ℝ) (v : ℝ≥0) (a : ℝ) : ℝ :=
  (a - μ) / v

private lemma scoreEstimate_eq (f₀ g k μ : ℝ) (v : ℝ≥0) (b a x : ℝ) :
    scoreEstimate f₀ g k μ v b a x = pPart f₀ g k μ v b a + qPart μ v a * x := by
  unfold scoreEstimate pPart qPart quadReward
  ring

private lemma continuous_pPart (f₀ g k μ : ℝ) (v : ℝ≥0) (b : ℝ) :
    Continuous (pPart f₀ g k μ v b) := by
  unfold pPart; fun_prop

private lemma continuous_qPart (μ : ℝ) (v : ℝ≥0) : Continuous (qPart μ v) := by
  unfold qPart; fun_prop

variable (f₀ g k μ : ℝ) (v : ℝ≥0) (b : ℝ)

private lemma pPart_poly : pPart f₀ g k μ v b = fun x =>
    0 + (f₀ - b) / v * (x - μ) + g / v * (x - μ) ^ 2 + (-(k / 2) / v) * (x - μ) ^ 3 +
      0 * (x - μ) ^ 4 + 0 * (x - μ) ^ 5 + 0 * (x - μ) ^ 6 := by
  funext x; unfold pPart; ring

private lemma pPart_sq_poly : (fun x => pPart f₀ g k μ v b x ^ 2) = fun x =>
    0 + 0 * (x - μ) + (f₀ - b) ^ 2 / (v : ℝ) ^ 2 * (x - μ) ^ 2 +
      2 * (f₀ - b) * g / (v : ℝ) ^ 2 * (x - μ) ^ 3 +
      (g ^ 2 - (f₀ - b) * k) / (v : ℝ) ^ 2 * (x - μ) ^ 4 + (-(g * k)) / (v : ℝ) ^ 2 * (x - μ) ^ 5 +
      k ^ 2 / 4 / (v : ℝ) ^ 2 * (x - μ) ^ 6 := by
  funext x; unfold pPart; ring

private lemma pPart_mul_qPart_poly : (fun x => pPart f₀ g k μ v b x * qPart μ v x) = fun x =>
    0 + 0 * (x - μ) + (f₀ - b) / (v : ℝ) ^ 2 * (x - μ) ^ 2 + g / (v : ℝ) ^ 2 * (x - μ) ^ 3 +
      (-(k / 2)) / (v : ℝ) ^ 2 * (x - μ) ^ 4 + 0 * (x - μ) ^ 5 + 0 * (x - μ) ^ 6 := by
  funext x; unfold pPart qPart; ring

private lemma qPart_poly : qPart μ v = fun x =>
    0 + 1 / (v : ℝ) * (x - μ) + 0 * (x - μ) ^ 2 + 0 * (x - μ) ^ 3 + 0 * (x - μ) ^ 4 +
      0 * (x - μ) ^ 5 + 0 * (x - μ) ^ 6 := by
  funext x; unfold qPart; ring

private lemma qPart_sq_poly : (fun x => qPart μ v x ^ 2) = fun x =>
    0 + 0 * (x - μ) + 1 / (v : ℝ) ^ 2 * (x - μ) ^ 2 + 0 * (x - μ) ^ 3 + 0 * (x - μ) ^ 4 +
      0 * (x - μ) ^ 5 + 0 * (x - μ) ^ 6 := by
  funext x; unfold qPart; ring

end Estimate

/-! ### The theorems -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {A ξ : Ω → ℝ} {f₀ g k μ τ : ℝ} {v : ℝ≥0}

omit [IsProbabilityMeasure P] in
-- The mean and the integrability of the estimate.
private lemma mean_estimate (hA : HasLaw A (gaussianReal μ v) P) (hv : v ≠ 0)
    (hξ : Integrable ξ P) (hξ0 : ∫ ω, ξ ω ∂P = 0) (hind : IndepFun A ξ P) (b : ℝ) :
    Integrable (fun ω => scoreEstimate f₀ g k μ v b (A ω) (ξ ω)) P ∧
    ∫ ω, scoreEstimate f₀ g k μ v b (A ω) (ξ ω) ∂P = g := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  simp_rw [scoreEstimate_eq]
  have hp : Integrable (fun ω => pPart f₀ g k μ v b (A ω)) P := by
    have := hA.integrable_comp (f := pPart f₀ g k μ v b) (by
      rw [pPart_poly]; exact integrable_poly μ v _ _ _ _ _ _ _)
    exact this
  have hqA : Integrable (fun ω => qPart μ v (A ω)) P := by
    have := hA.integrable_comp (f := qPart μ v) (by
      rw [qPart_poly]; exact integrable_poly μ v _ _ _ _ _ _ _)
    exact this
  have hind' : IndepFun (fun ω => qPart μ v (A ω)) ξ P :=
    hind.comp (continuous_qPart μ v).measurable measurable_id
  have hqξ : Integrable (fun ω => qPart μ v (A ω) * ξ ω) P := hind'.integrable_mul hqA hξ
  refine ⟨hp.add hqξ, ?_⟩
  rw [integral_add hp hqξ]
  have h1 : ∫ ω, pPart f₀ g k μ v b (A ω) ∂P = g := by
    have := hA.integral_comp (f := pPart f₀ g k μ v b)
      (continuous_pPart f₀ g k μ v b).aestronglyMeasurable
    simp only [Function.comp_def] at this
    rw [this, pPart_poly, integral_poly]
    field_simp
    ring
  have h2 : ∫ ω, qPart μ v (A ω) * ξ ω ∂P = 0 := by
    have := hind.integral_fun_comp_mul_comp (f := qPart μ v) (g := id) hA.aemeasurable
      hξ.aemeasurable (continuous_qPart μ v).aestronglyMeasurable aestronglyMeasurable_id
    simp only [id] at this
    rw [this, hξ0, mul_zero]
  rw [h1, h2, add_zero]

-- The variance of the estimate, and its square integrability.
private lemma variance_estimate (hA : HasLaw A (gaussianReal μ v) P) (hv : v ≠ 0)
    (hξ : MemLp ξ 2 P) (hξ0 : ∫ ω, ξ ω ∂P = 0) (hτ : ∫ ω, ξ ω ^ 2 ∂P = τ ^ 2)
    (hind : IndepFun A ξ P) (b : ℝ) :
    MemLp (fun ω => scoreEstimate f₀ g k μ v b (A ω) (ξ ω)) 2 P ∧
    Var[fun ω => scoreEstimate f₀ g k μ v b (A ω) (ξ ω); P] =
      (τ ^ 2 + (b - bestBaseline f₀ k v) ^ 2) / v + 2 * g ^ 2 + 3 / 2 * k ^ 2 * v := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hξ1 : Integrable ξ P := hξ.integrable one_le_two
  have hξ2 : Integrable (fun ω => ξ ω ^ 2) P := hξ.integrable_sq
  obtain ⟨hGint, hGmean⟩ := mean_estimate (f₀ := f₀) (g := g) (k := k) hA hv hξ1 hξ0 hind b
  simp_rw [scoreEstimate_eq] at hGint hGmean ⊢
  have hcomp : ∀ φ : ℝ → ℝ, Integrable φ (gaussianReal μ v) →
      Integrable (fun ω => φ (A ω)) P := fun φ hφ => hA.integrable_comp hφ
  have hp2 : Integrable (fun ω => pPart f₀ g k μ v b (A ω) ^ 2) P :=
    hcomp (fun x => pPart f₀ g k μ v b x ^ 2) (by
      rw [pPart_sq_poly]; exact integrable_poly μ v _ _ _ _ _ _ _)
  have hpq : Integrable (fun ω => pPart f₀ g k μ v b (A ω) * qPart μ v (A ω)) P :=
    hcomp (fun x => pPart f₀ g k μ v b x * qPart μ v x) (by
      rw [pPart_mul_qPart_poly]; exact integrable_poly μ v _ _ _ _ _ _ _)
  have hq2 : Integrable (fun ω => qPart μ v (A ω) ^ 2) P :=
    hcomp (fun x => qPart μ v x ^ 2) (by
      rw [qPart_sq_poly]; exact integrable_poly μ v _ _ _ _ _ _ _)
  have hcpq : Continuous fun x => pPart f₀ g k μ v b x * qPart μ v x :=
    (continuous_pPart f₀ g k μ v b).mul (continuous_qPart μ v)
  have hcq2 : Continuous fun x => qPart μ v x ^ 2 := (continuous_qPart μ v).pow 2
  have hind1 : IndepFun (fun ω => pPart f₀ g k μ v b (A ω) * qPart μ v (A ω)) ξ P :=
    hind.comp hcpq.measurable measurable_id
  have hind2 : IndepFun (fun ω => qPart μ v (A ω) ^ 2) (fun ω => ξ ω ^ 2) P :=
    hind.comp hcq2.measurable (measurable_id.pow_const 2)
  have hT1 : Integrable (fun ω => pPart f₀ g k μ v b (A ω) * qPart μ v (A ω) * ξ ω) P :=
    hind1.integrable_mul hpq hξ1
  have hT2 : Integrable (fun ω => qPart μ v (A ω) ^ 2 * ξ ω ^ 2) P :=
    hind2.integrable_mul hq2 hξ2
  have hsq : (fun ω => (pPart f₀ g k μ v b (A ω) + qPart μ v (A ω) * ξ ω) ^ 2) = fun ω =>
      pPart f₀ g k μ v b (A ω) ^ 2 + 2 * (pPart f₀ g k μ v b (A ω) * qPart μ v (A ω) * ξ ω) +
        qPart μ v (A ω) ^ 2 * ξ ω ^ 2 := by
    funext ω; ring
  have hGsq : Integrable (fun ω => (pPart f₀ g k μ v b (A ω) + qPart μ v (A ω) * ξ ω) ^ 2) P := by
    rw [hsq]; exact (hp2.add (hT1.const_mul 2)).add hT2
  have hmem : MemLp (fun ω => pPart f₀ g k μ v b (A ω) + qPart μ v (A ω) * ξ ω) 2 P :=
    (memLp_two_iff_integrable_sq hGint.aestronglyMeasurable).2 hGsq
  refine ⟨hmem, ?_⟩
  rw [variance_eq_sub hmem]
  have e1 : ∫ ω, pPart f₀ g k μ v b (A ω) ^ 2 ∂P =
      ((f₀ - b) ^ 2 * v + (g ^ 2 - (f₀ - b) * k) * (3 * v ^ 2) + k ^ 2 / 4 * (15 * v ^ 3)) /
        (v : ℝ) ^ 2 := by
    have := hA.integral_comp (f := fun x => pPart f₀ g k μ v b x ^ 2)
      ((continuous_pPart f₀ g k μ v b).pow 2).aestronglyMeasurable
    simp only [Function.comp_def] at this
    rw [this, pPart_sq_poly, integral_poly]
    field_simp
    ring
  have e2 : ∫ ω, pPart f₀ g k μ v b (A ω) * qPart μ v (A ω) * ξ ω ∂P = 0 := by
    have := hind.integral_fun_comp_mul_comp (f := fun x => pPart f₀ g k μ v b x * qPart μ v x)
      (g := id) hA.aemeasurable hξ1.aemeasurable hcpq.aestronglyMeasurable
      aestronglyMeasurable_id
    simp only [id] at this
    rw [this, hξ0, mul_zero]
  have e3 : ∫ ω, qPart μ v (A ω) ^ 2 * ξ ω ^ 2 ∂P = τ ^ 2 / v := by
    rw [hind.integral_fun_comp_mul_comp (f := fun x => qPart μ v x ^ 2) (g := fun x => x ^ 2)
      hA.aemeasurable hξ1.aemeasurable hcq2.aestronglyMeasurable
      (continuous_pow 2).aestronglyMeasurable, hτ]
    have := hA.integral_comp (f := fun x => qPart μ v x ^ 2) hcq2.aestronglyMeasurable
    simp only [Function.comp_def] at this
    rw [this, qPart_sq_poly, integral_poly]
    field_simp
    ring
  have hE2 : ∫ ω, ((fun ω => pPart f₀ g k μ v b (A ω) + qPart μ v (A ω) * ξ ω) ^ 2) ω ∂P =
      ((f₀ - b) ^ 2 * v + (g ^ 2 - (f₀ - b) * k) * (3 * v ^ 2) + k ^ 2 / 4 * (15 * v ^ 3)) /
        (v : ℝ) ^ 2 + τ ^ 2 / v := by
    simp only [Pi.pow_apply]
    have hI1 : Integrable (fun ω => pPart f₀ g k μ v b (A ω) ^ 2 +
        2 * (pPart f₀ g k μ v b (A ω) * qPart μ v (A ω) * ξ ω)) P := hp2.add (hT1.const_mul 2)
    rw [hsq, integral_add hI1 hT2, integral_add hp2 (hT1.const_mul 2),
      integral_const_mul, e1, e2, e3]
    ring
  rw [hE2, hGmean, bestBaseline]
  field_simp
  ring

omit [IsProbabilityMeasure P] in
/-- **For a quadratic reward with an integrable noise of mean $0$ independent of the action and a
Gaussian policy of variance $\sigma^2 > 0$, the score-function estimate with any baseline is
unbiased: its mean is the slope at the mean action, the derivative of the mean reward.** One
decision is taken by a Gaussian policy: the action $A$ has the Gaussian law with mean $\mu$ and
variance $\sigma^2 > 0$. The reward is $R = f(A) + \xi$, where $f(x) = f_0 + g (x - \mu) - (k/2)
(x - \mu)^2$ is a quadratic reward with the value $f_0$, the slope $g$ and the curvature $-k$ at
$\mu$, and the noise $\xi$ is integrable and independent of $A$, with mean $0$. With a baseline $b$,
the score-function estimate of the derivative of the mean reward with respect to $\mu$ is $G_b =
(R - b)(A - \mu)/\sigma^2$. Then for every baseline $b$:

1. $G_b$ is integrable;
2. $\mathbb{E}\, G_b = g$;
3. $g$ is the derivative at $m = \mu$ of the mean reward $m \mapsto \mathbb{E} f(X_m)$, where $X_m$
   has the Gaussian law with mean $m$ and variance $\sigma^2$.

Source: items 2 and 3 together, the mean of the estimate as the derivative of the mean reward with
respect to $\mu$, are a case of Theorem 1 in Section 4 of R. J. Williams, *Simple Statistical
Gradient-Following Algorithms for Connectionist Reinforcement Learning*, Machine Learning 8 (1992),
229–256, for every baseline that does not depend on the action, applied in Section 6, equations
(12)–(13), to a Gaussian unit, whose estimate is $(r - b)(y - \mu)/\sigma^2$ (not read; unverified);
for this reward item 2 also follows from Stein's lemma: C. M. Stein, *Estimation of the mean of a
multivariate normal distribution*, Ann. Statist. 9 (1981), 1135–1151 (not read; unverified). Derived
here: item 1, with its proof. -/
theorem scoreEstimate_unbiased (hA : HasLaw A (gaussianReal μ v) P) (hv : v ≠ 0)
    (hξ : Integrable ξ P) (hξ0 : ∫ ω, ξ ω ∂P = 0) (hind : IndepFun A ξ P) (b : ℝ) :
    Integrable (fun ω => scoreEstimate f₀ g k μ v b (A ω) (ξ ω)) P ∧
    ∫ ω, scoreEstimate f₀ g k μ v b (A ω) (ξ ω) ∂P = g ∧
    HasDerivAt (fun m => ∫ x, quadReward f₀ g k μ x ∂gaussianReal m v) g μ := by
  obtain ⟨h1, h2⟩ := mean_estimate hA hv hξ hξ0 hind b
  refine ⟨h1, h2, ?_⟩
  have hJ : (fun m => ∫ x, quadReward f₀ g k μ x ∂gaussianReal m v) = fun m =>
      f₀ + g * (m - μ) - k / 2 * (m - μ) ^ 2 - k / 2 * v := by
    funext m
    have e : (fun x => quadReward f₀ g k μ x) = fun x =>
        (f₀ + g * (m - μ) - k / 2 * (m - μ) ^ 2) + (g - k * (m - μ)) * (x - m) +
          (-(k / 2)) * (x - m) ^ 2 + 0 * (x - m) ^ 3 + 0 * (x - m) ^ 4 + 0 * (x - m) ^ 5 +
          0 * (x - m) ^ 6 := by
      funext x; unfold quadReward; ring
    rw [e, integral_poly]
    ring
  rw [hJ]
  have hd : HasDerivAt (fun m : ℝ => f₀ + g * (m - μ) - k / 2 * (m - μ) ^ 2 - k / 2 * v)
      (0 + g * 1 - k / 2 * (2 * (μ - μ) ^ 1 * 1) - 0) μ := by
    have h1 := ((hasDerivAt_id μ).sub_const μ).const_mul g
    have h2 := (((hasDerivAt_id μ).sub_const μ).fun_pow 2).const_mul (k / 2)
    have := (((hasDerivAt_const μ f₀).add h1).sub h2).sub (hasDerivAt_const μ (k / 2 * (v : ℝ)))
    convert this using 1
    · funext m
      simp only [Pi.add_apply, Pi.sub_apply, id_eq]
    · simp
  convert hd using 1
  simp

/-- **For a quadratic reward with a square-integrable noise of mean $0$ and variance $\tau^2$
independent of the action and a Gaussian policy of variance $\sigma^2 > 0$, the score-function
estimate with baseline $b$ has the variance $(\tau^2 + (b - b^*)^2)/\sigma^2 + 2g^2 +
(3/2)k^2\sigma^2$ with $b^* = f_0 - (3/2)k\sigma^2$.** One decision is taken by a Gaussian policy:
the action $A$ has the Gaussian law with mean $\mu$ and variance $\sigma^2 > 0$. The reward is $R =
f(A) + \xi$, where $f(x) = f_0 + g (x - \mu) - (k/2) (x - \mu)^2$ is a quadratic reward with the
value $f_0$, the slope $g$ and the curvature $-k$ at $\mu$, and the noise $\xi$ is square integrable
and independent of $A$, with mean $0$ and variance $\tau^2$, that is $\mathbb{E}\, \xi^2 = \tau^2$.
With a baseline $b$, the score-function estimate of the derivative of the mean reward with respect
to $\mu$ is $G_b = (R - b)(A - \mu)/\sigma^2$. Let $b^* = f_0 - (3/2) k \sigma^2$. Then for every
baseline $b$:

1. $G_b$ is square integrable;
2. $\mathrm{Var}\, G_b = (\tau^2 + (b - b^*)^2)/\sigma^2 + 2 g^2 + (3/2) k^2 \sigma^2$.

Source: derived here. The estimate is the score-function estimate with a baseline of R. J. Williams,
*Simple Statistical Gradient-Following Algorithms for Connectionist Reinforcement Learning*, Machine
Learning 8 (1992), 229–256, equations (12)–(13) (not read; unverified). -/
theorem variance_scoreEstimate (hA : HasLaw A (gaussianReal μ v) P) (hv : v ≠ 0)
    (hξ : MemLp ξ 2 P) (hξ0 : ∫ ω, ξ ω ∂P = 0) (hτ : ∫ ω, ξ ω ^ 2 ∂P = τ ^ 2)
    (hind : IndepFun A ξ P) (b : ℝ) :
    MemLp (fun ω => scoreEstimate f₀ g k μ v b (A ω) (ξ ω)) 2 P ∧
    Var[fun ω => scoreEstimate f₀ g k μ v b (A ω) (ξ ω); P] =
      (τ ^ 2 + (b - bestBaseline f₀ k v) ^ 2) / v + 2 * g ^ 2 + 3 / 2 * k ^ 2 * v :=
  variance_estimate hA hv hξ hξ0 hτ hind b

/-- **For a quadratic reward with a square-integrable noise of mean $0$ and variance $\tau^2$
independent of the action and a Gaussian policy of variance $\sigma^2 > 0$, the baseline of least
variance is $f_0 - (3/2)k\sigma^2$, and the mean reward $f_0 - (1/2)k\sigma^2$ as baseline costs
$k^2\sigma^2$ more variance.** One decision is taken by a Gaussian policy: the action $A$ has the
Gaussian law with mean $\mu$ and variance $\sigma^2 > 0$. The reward is $R = f(A) + \xi$, where
$f(x) = f_0 + g (x - \mu) - (k/2) (x - \mu)^2$ is a quadratic reward with the value $f_0$, the slope
$g$ and the curvature $-k$ at $\mu$, and the noise $\xi$ is square integrable and independent of
$A$, with mean $0$ and variance $\tau^2$, that is $\mathbb{E}\, \xi^2 = \tau^2$. With a baseline
$b$, the score-function estimate of the derivative of the mean reward with respect to $\mu$ is
$G_b = (R - b)(A - \mu)/\sigma^2$. Let $b^* = f_0 - (3/2) k \sigma^2$. Then:

1. for every baseline $b$, $\mathrm{Var}\, G_{b^*} \le \mathrm{Var}\, G_b$, with equality exactly
   when $b = b^*$;
2. the mean reward is $\mathbb{E} R = f_0 - (1/2) k \sigma^2$;
3. with the mean reward as baseline, the variance is $\mathrm{Var}\, G_{b^*} + k^2 \sigma^2$.

Source: the baseline of least variance is the best coefficient of a control variate: Art B. Owen,
*Monte Carlo Theory, Methods and Examples*, 2013, chapter 8, §8.9, p. 29 (not read; unverified).
Derived here: the value $f_0 - (3/2) k\sigma^2$ and items 2 and 3, with their proofs. -/
theorem bestBaseline_spec (hA : HasLaw A (gaussianReal μ v) P) (hv : v ≠ 0)
    (hξ : MemLp ξ 2 P) (hξ0 : ∫ ω, ξ ω ∂P = 0) (hτ : ∫ ω, ξ ω ^ 2 ∂P = τ ^ 2)
    (hind : IndepFun A ξ P) :
    (∀ b, Var[fun ω => scoreEstimate f₀ g k μ v (bestBaseline f₀ k v) (A ω) (ξ ω); P] ≤
        Var[fun ω => scoreEstimate f₀ g k μ v b (A ω) (ξ ω); P] ∧
      (Var[fun ω => scoreEstimate f₀ g k μ v b (A ω) (ξ ω); P] =
          Var[fun ω => scoreEstimate f₀ g k μ v (bestBaseline f₀ k v) (A ω) (ξ ω); P] ↔
        b = bestBaseline f₀ k v)) ∧
    ∫ ω, (quadReward f₀ g k μ (A ω) + ξ ω) ∂P = f₀ - k / 2 * v ∧
    Var[fun ω => scoreEstimate f₀ g k μ v (f₀ - k / 2 * v) (A ω) (ξ ω); P] =
      Var[fun ω => scoreEstimate f₀ g k μ v (bestBaseline f₀ k v) (A ω) (ξ ω); P] +
        k ^ 2 * v := by
  have hv' : (0 : ℝ) < v := by
    exact_mod_cast (pos_iff_ne_zero.2 hv)
  have hV := fun b => (variance_estimate (f₀ := f₀) (g := g) (k := k) hA hv hξ hξ0 hτ hind b).2
  refine ⟨fun b => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hV, hV, sub_self]
    have : 0 ≤ (b - bestBaseline f₀ k v) ^ 2 / v := div_nonneg (sq_nonneg _) hv'.le
    have e : (τ ^ 2 + (b - bestBaseline f₀ k v) ^ 2) / v =
        (τ ^ 2 + 0 ^ 2) / v + (b - bestBaseline f₀ k v) ^ 2 / v := by ring
    linarith
  · rw [hV, hV, sub_self]
    constructor
    · intro h
      have : (b - bestBaseline f₀ k v) ^ 2 / v = 0 := by
        have e : (τ ^ 2 + (b - bestBaseline f₀ k v) ^ 2) / v =
            (τ ^ 2 + 0 ^ 2) / v + (b - bestBaseline f₀ k v) ^ 2 / v := by ring
        linarith
      have := (div_eq_zero_iff.1 this).resolve_right hv'.ne'
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    · intro h
      rw [h, sub_self]
  · have hξ1 : Integrable ξ P := hξ.integrable one_le_two
    have hf : Integrable (fun ω => quadReward f₀ g k μ (A ω)) P := by
      have e : (fun x => quadReward f₀ g k μ x) = fun x =>
          f₀ + g * (x - μ) + (-(k / 2)) * (x - μ) ^ 2 + 0 * (x - μ) ^ 3 + 0 * (x - μ) ^ 4 +
            0 * (x - μ) ^ 5 + 0 * (x - μ) ^ 6 := by
        funext x; unfold quadReward; ring
      exact hA.integrable_comp (f := fun x => quadReward f₀ g k μ x) (by
        rw [e]; exact integrable_poly μ v _ _ _ _ _ _ _)
    rw [integral_add hf hξ1, hξ0, add_zero]
    have := hA.integral_comp (f := fun x => quadReward f₀ g k μ x)
      (by unfold quadReward; fun_prop :
        Continuous fun x => quadReward f₀ g k μ x).aestronglyMeasurable
    simp only [Function.comp_def] at this
    have e : (fun x => quadReward f₀ g k μ x) = fun x =>
        f₀ + g * (x - μ) + (-(k / 2)) * (x - μ) ^ 2 + 0 * (x - μ) ^ 3 + 0 * (x - μ) ^ 4 +
          0 * (x - μ) ^ 5 + 0 * (x - μ) ^ 6 := by
      funext x; unfold quadReward; ring
    rw [this, e, integral_poly]
    ring
  · rw [hV, hV, bestBaseline]
    field_simp
    ring

/-- **For a quadratic reward with a square-integrable noise of mean $0$ and variance $\tau^2$
independent of the action and a Gaussian policy of variance $\sigma^2 > 0$, the variance of the
score-function estimate with the best baseline is at least $2g^2 + \sqrt{6}\, |\tau| |k|$, with
equality, for $k \ne 0$, exactly when $\sigma^2 = \sqrt{2/3}\, |\tau|/|k|$.** One decision is taken
by a Gaussian policy: the action $A$ has the Gaussian law with mean $\mu$ and variance $\sigma^2 >
0$. The reward is $R = f(A) + \xi$, where $f(x) = f_0 + g (x - \mu) - (k/2) (x - \mu)^2$ is a
quadratic reward with the value $f_0$, the slope $g$ and the curvature $-k$ at $\mu$, and the noise
$\xi$ is square integrable and independent of $A$, with mean $0$ and variance $\tau^2$, that is
$\mathbb{E}\, \xi^2 = \tau^2$. With a baseline $b$, the score-function estimate of the derivative of
the mean reward with respect to $\mu$ is $G_b = (R - b)(A - \mu)/\sigma^2$. Let $b^* = f_0 - (3/2) k
\sigma^2$. Then:

1. $\mathrm{Var}\, G_{b^*} \ge 2 g^2 + \sqrt{6}\, |\tau| |k|$;
2. if $k \ne 0$, there is equality exactly when $\sigma^2 = \sqrt{2/3}\, |\tau| / |k|$.

Source: derived here. The estimate is the score-function estimate with a baseline of R. J. Williams,
*Simple Statistical Gradient-Following Algorithms for Connectionist Reinforcement Learning*, Machine
Learning 8 (1992), 229–256, equations (12)–(13) (not read; unverified). -/
theorem best_exploration_noise (hA : HasLaw A (gaussianReal μ v) P) (hv : v ≠ 0)
    (hξ : MemLp ξ 2 P) (hξ0 : ∫ ω, ξ ω ∂P = 0) (hτ : ∫ ω, ξ ω ^ 2 ∂P = τ ^ 2)
    (hind : IndepFun A ξ P) :
    2 * g ^ 2 + √6 * |τ| * |k| ≤
      Var[fun ω => scoreEstimate f₀ g k μ v (bestBaseline f₀ k v) (A ω) (ξ ω); P] ∧
    (k ≠ 0 →
      (Var[fun ω => scoreEstimate f₀ g k μ v (bestBaseline f₀ k v) (A ω) (ξ ω); P] =
          2 * g ^ 2 + √6 * |τ| * |k| ↔ (v : ℝ) = √(2 / 3) * |τ| / |k|)) := by
  have hv' : (0 : ℝ) < v := by
    exact_mod_cast (pos_iff_ne_zero.2 hv)
  rw [(variance_estimate (f₀ := f₀) (g := g) (k := k) hA hv hξ hξ0 hτ hind _).2, sub_self]
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have h6pos : 0 < √6 := sqrt_pos.2 (by norm_num)
  -- the excess over the bound is a square divided by `v`
  have key : (τ ^ 2 + 0 ^ 2) / v + 2 * g ^ 2 + 3 / 2 * k ^ 2 * v -
      (2 * g ^ 2 + √6 * |τ| * |k|) = (|τ| - √6 / 2 * |k| * v) ^ 2 / v := by
    have hτ2 : τ ^ 2 = |τ| ^ 2 := (sq_abs τ).symm
    have hk2 : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
    have hexp : (|τ| - √6 / 2 * |k| * v) ^ 2 =
        |τ| ^ 2 - √6 * |τ| * |k| * v + √6 ^ 2 / 4 * |k| ^ 2 * v ^ 2 := by ring
    rw [hτ2, hk2, hexp, h6]
    field_simp
    ring
  have hnn : 0 ≤ (|τ| - √6 / 2 * |k| * v) ^ 2 / v := div_nonneg (sq_nonneg _) hv'.le
  refine ⟨by linarith, fun hk => ?_⟩
  have hkpos : 0 < |k| := abs_pos.2 hk
  have h23 : √(2 / 3) = 2 / √6 := by
    rw [eq_div_iff h6pos.ne', ← sqrt_mul (by norm_num), show (2 / 3 * 6 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  constructor
  · intro h
    have h0 : (|τ| - √6 / 2 * |k| * v) ^ 2 / v = 0 := by linarith
    have := (div_eq_zero_iff.1 h0).resolve_right hv'.ne'
    have h1 : |τ| = √6 / 2 * |k| * v := by
      have := pow_eq_zero_iff two_ne_zero |>.1 this
      linarith
    rw [h23, h1]
    field_simp
  · intro h
    have h1 : |τ| = √6 / 2 * |k| * v := by
      rw [h, h23]
      field_simp
    have h0 : (|τ| - √6 / 2 * |k| * v) ^ 2 / v = 0 := by
      rw [← h1, sub_self]
      simp
    linarith

end Cslib.MachineLearning.GaussianScoreGradient
