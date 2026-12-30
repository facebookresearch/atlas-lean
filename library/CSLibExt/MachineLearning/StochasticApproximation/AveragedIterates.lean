/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Module

/-!
# Averaging the iterates of a linear recursion with a constant step

Temporal differences, least squares and many other learning rules are linear recursions with noise:
$x_{t+1} = x_t - \eta (A x_t - b + \xi_t)$, where $A$ is a continuous linear map of a real inner
product space, $A x^* = b$, $\eta$ is a constant step and $\xi_t$ is the noise, which may depend on
the iterates. With a constant step, the error of the last iterate need not vanish. For the average
$\bar x_n = \frac{1}{n} \sum_{t < n} x_t$ of the iterates, the residual $A(\bar x_n - x^*)$ is
$(x_0 - x_n) / (\eta n)$ minus the average of the noises. When the noises are uncorrelated with
mean square at most $\sigma^2$, their average has a root mean square of at most $\sigma / \sqrt n$,
whatever the step.

## Results

* `averaged_iterates`: for $\eta \ne 0$ and $n \ge 1$, along every path,
  $A(\bar x_n - x^*) = (x_0 - x_n) / (\eta n) - \frac{1}{n} \sum_{t < n} \xi_t$. For random
  iterates (on any measure space, for instance a probability space) with $\eta > 0$, $n \ge 1$
  and $\sigma, R \ge 0$: if the noises up to $n - 1$ are
  square integrable, uncorrelated ($\mathbb{E}\langle \xi_s, \xi_t \rangle = 0$ for $s \ne t$) and
  of mean square at most $\sigma^2$, and $\mathbb{E}\|x_0 - x_n\|^2 \le R^2$, then
  $(\mathbb{E}\|A(\bar x_n - x^*)\|^2)^{1/2} \le \sigma / \sqrt n + R / (\eta n)$.
* `constant_step_iterate`: for random iterates on a probability space, with $x_0$ and the noises
  square integrable and
  $\mathbb{E}\langle (x_t - x^*) - \eta A (x_t - x^*), \xi_t \rangle = 0$ for every $t$: if
  $\|v - \eta A v\| \le q \|v\|$ for every $v$, with $0 \le q < 1$, and the noises have mean square
  at most $\sigma^2$, then for every $n$
  $\mathbb{E}\|x_n - x^*\|^2 \le q^{2n} \mathbb{E}\|x_0 - x^*\|^2 + \eta^2 \sigma^2 / (1 - q^2)$.
  If $A$ is $a$ times the identity, $0 < \eta a < 2$ and
  the noises have mean square exactly $\sigma^2$, then $\mathbb{E}\|x_n - x^*\|^2$ tends to
  $\eta \sigma^2 / (a (2 - \eta a))$, which is positive when $\sigma \ne 0$: the mean square error
  of the last iterate does not tend to $0$.

Both orthogonality conditions hold when $\xi_t$ has mean $0$ given the past, as for martingale
differences (not formalized). With a contraction, the second theorem bounds
$\mathbb{E}\|x_0 - x_n\|^2$ uniformly in $n$, so the average has an error of order $1 / \sqrt n$
whatever the step (this combination is not formalized). For temporal-difference learning of a
value function, $A = I - \gamma P$ up to the weighting of the states, so the bound is on the
Bellman error of the averaged estimate (not formalized).

## Implementation notes

The iterates `x : ℕ → E` (or `ℕ → Ω → E` when random) are given together with the recursion as a
hypothesis, so the noise `ξ` is arbitrary and may depend on the iterates; only its orthogonality is
used. Expectations are Bochner integrals against the measure `μ` (a probability measure in the
second theorem), and square integrability is `MemLp · 2 μ`.

Proof ideas. Summing the recursion gives the identity along each path. Uncorrelated noises give
$\mathbb{E}\|\sum_{t < n} \xi_t\|^2 = \sum_{t < n} \mathbb{E}\|\xi_t\|^2$, and
$\|u - v\|^2 \le (1 + \theta) \|u\|^2 + (1 + \theta^{-1}) \|v\|^2$ for every $\theta > 0$, with a
suitable $\theta$, gives the square root of a sum of squares. For the last iterate,
$x_{t+1} - x^* = (x_t - x^* - \eta A (x_t - x^*)) - \eta \xi_t$ with orthogonal terms, so the
mean square error satisfies $u_{t+1} \le q^2 u_t + \eta^2 \sigma^2$, with equality and
$q = |1 - \eta a|$ for a multiple of the identity.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of Stochastic Approximation by Averaging*, SIAM
  Journal on Control and Optimization 30, 1992 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.StochasticApproximation.AveragedIterates

open Finset MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The average of the iterates -/

-- Summing the recursion: the error of the average, along one path.
private lemma pathwise (A : E →L[ℝ] E) {b xstar : E} (hb : A xstar = b) {η : ℝ} (hη : η ≠ 0)
    {x ξ : ℕ → E} (hx : ∀ t, x (t + 1) = x t - η • (A (x t) - b + ξ t)) {n : ℕ} (hn : 1 ≤ n) :
    A ((n : ℝ)⁻¹ • ∑ t ∈ range n, x t - xstar) =
      (η * n)⁻¹ • (x 0 - x n) - (n : ℝ)⁻¹ • ∑ t ∈ range n, ξ t := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h1 : x n - x 0 = ∑ t ∈ range n, (-η) • (A (x t) - b + ξ t) := by
    rw [← sum_range_sub]
    exact sum_congr rfl fun t _ => by rw [hx t]; module
  have h2 : ∑ t ∈ range n, (A (x t) - b + ξ t) =
      A (∑ t ∈ range n, x t) - (n : ℝ) • b + ∑ t ∈ range n, ξ t := by
    rw [sum_add_distrib, sum_sub_distrib, map_sum, sum_const, card_range, Nat.cast_smul_eq_nsmul]
  have htel : x n - x 0 = -η • (A (∑ t ∈ range n, x t) - (n : ℝ) • b + ∑ t ∈ range n, ξ t) := by
    rw [h1, ← smul_sum, h2]
  have key : A (∑ t ∈ range n, x t) =
      (-η⁻¹) • (x n - x 0) + (n : ℝ) • b - ∑ t ∈ range n, ξ t := by
    rw [htel, smul_smul, neg_mul_neg, inv_mul_cancel₀ hη, one_smul]
    abel
  rw [map_sub, map_smul, key, hb, smul_sub, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hn0,
    one_smul, mul_inv]
  module

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

-- The inner product of two square-integrable functions is integrable.
private lemma integrable_inner_of_memLp {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => ⟪f ω, g ω⟫) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
  rw [h1, h2]

omit [InnerProductSpace ℝ E] in
private lemma integrable_sq_norm {f : Ω → E} (hf : MemLp f 2 μ) :
    Integrable (fun ω => ‖f ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

-- Uncorrelated noise: the mean square norm of a sum is the sum of the mean square norms.
private lemma integral_sq_norm_sum {ξ : ℕ → Ω → E} {n : ℕ} (hξ : ∀ t < n, MemLp (ξ t) 2 μ)
    (horth : ∀ s < n, ∀ t < n, s ≠ t → ∫ ω, ⟪ξ s ω, ξ t ω⟫ ∂μ = 0) :
    ∫ ω, ‖∑ t ∈ range n, ξ t ω‖ ^ 2 ∂μ = ∑ t ∈ range n, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ := by
  have hexp : ∀ ω, ‖∑ t ∈ range n, ξ t ω‖ ^ 2 =
      ∑ s ∈ range n, ∑ t ∈ range n, ⟪ξ s ω, ξ t ω⟫ := fun ω => by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact sum_congr rfl fun s _ => inner_sum _ _ _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun s hs => integrable_finsetSum _ fun t ht =>
    integrable_inner_of_memLp (hξ s (mem_range.1 hs)) (hξ t (mem_range.1 ht))]
  refine sum_congr rfl fun s hs => ?_
  rw [integral_finsetSum _ fun t ht =>
    integrable_inner_of_memLp (hξ s (mem_range.1 hs)) (hξ t (mem_range.1 ht)),
    sum_eq_single s (fun t ht hts => horth s (mem_range.1 hs) t (mem_range.1 ht) (Ne.symm hts))
      (fun h => absurd hs h)]
  simp_rw [real_inner_self_eq_norm_sq]

-- `‖u - v‖² ≤ (1 + θ) ‖u‖² + (1 + θ⁻¹) ‖v‖²` for `θ > 0`.
omit [InnerProductSpace ℝ E] in
private lemma norm_sub_sq_le {u v : E} {θ : ℝ} (hθ : 0 < θ) :
    ‖u - v‖ ^ 2 ≤ (1 + θ) * ‖u‖ ^ 2 + (1 + θ⁻¹) * ‖v‖ ^ 2 := by
  have h1 := norm_sub_le u v
  have h2 : 0 ≤ θ⁻¹ * (θ * ‖u‖ - ‖v‖) ^ 2 := by positivity
  have h3 : θ⁻¹ * (θ * ‖u‖ - ‖v‖) ^ 2 = θ * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + θ⁻¹ * ‖v‖ ^ 2 := by
    field_simp
    ring
  nlinarith [norm_nonneg (u - v), norm_nonneg u, norm_nonneg v]

/-! ### The theorems -/

/-- **The residual of the average of the iterates of a constant step.** Let $E$ be a real inner
product space, let $A : E \to E$ be a continuous linear map, let $b, x^* \in E$ with $A x^* = b$,
and let $\eta$ be a real number. Let $x_0, x_1, \dots$ and $\xi_0, \xi_1, \dots$ in $E$ satisfy
$x_{t+1} = x_t - \eta (A x_t - b + \xi_t)$ for every $t$, and let
$\bar x_n = \frac{1}{n} \sum_{t < n} x_t$ be the average of the first $n$ iterates. Then:

1. if $\eta \ne 0$, then for every $n \ge 1$,
   $A(\bar x_n - x^*) = \frac{x_0 - x_n}{\eta n} - \frac{1}{n} \sum_{t < n} \xi_t$;
2. let the iterates and the noises be random, on a measure space, with $\mathbb{E}$ the integral
   against the measure (for instance a probability), and satisfy the recursion along every
   outcome, and let $\eta > 0$, $n \ge 1$ and $\sigma, R \ge 0$. If for all
   $s, t < n$ the noise $\xi_t$ is square integrable, $\mathbb{E}\langle \xi_s, \xi_t \rangle = 0$
   when $s \ne t$, and $\mathbb{E}\|\xi_t\|^2 \le \sigma^2$, and if $x_0 - x_n$ is square integrable
   with $\mathbb{E}\|x_0 - x_n\|^2 \le R^2$, then
   $(\mathbb{E}\|A(\bar x_n - x^*)\|^2)^{1/2} \le \sigma / \sqrt n + R / (\eta n)$.

Source: derived here. Background: B. T. Polyak and A. B. Juditsky, *Acceleration of
Stochastic Approximation by Averaging*, SIAM Journal on Control and Optimization 30, 1992 (not
read; unverified). -/
theorem averaged_iterates (A : E →L[ℝ] E) {b xstar : E} (hb : A xstar = b) {η : ℝ} :
    (∀ x ξ : ℕ → E, (∀ t, x (t + 1) = x t - η • (A (x t) - b + ξ t)) → η ≠ 0 → ∀ n : ℕ, 1 ≤ n →
      A ((n : ℝ)⁻¹ • ∑ t ∈ range n, x t - xstar) =
        (η * n)⁻¹ • (x 0 - x n) - (n : ℝ)⁻¹ • ∑ t ∈ range n, ξ t) ∧
    (∀ x ξ : ℕ → Ω → E, (∀ t ω, x (t + 1) ω = x t ω - η • (A (x t ω) - b + ξ t ω)) → 0 < η →
      ∀ n : ℕ, 1 ≤ n → ∀ σ R : ℝ, 0 ≤ σ → 0 ≤ R → (∀ t < n, MemLp (ξ t) 2 μ) →
      (∀ s < n, ∀ t < n, s ≠ t → ∫ ω, ⟪ξ s ω, ξ t ω⟫ ∂μ = 0) →
      (∀ t < n, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ σ ^ 2) → MemLp (fun ω => x 0 ω - x n ω) 2 μ →
      ∫ ω, ‖x 0 ω - x n ω‖ ^ 2 ∂μ ≤ R ^ 2 →
      √(∫ ω, ‖A ((n : ℝ)⁻¹ • ∑ t ∈ range n, x t ω - xstar)‖ ^ 2 ∂μ) ≤
        σ / √n + R / (η * n)) := by
  refine ⟨fun x ξ hx hη n hn => pathwise A hb hη hx hn, ?_⟩
  intro x ξ hx hη n hn σ R hσ hR hξ horth hσξ hxn hRx
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set U : Ω → E := fun ω => (η * n)⁻¹ • (x 0 ω - x n ω) with hU
  set V : Ω → E := fun ω => (n : ℝ)⁻¹ • ∑ t ∈ range n, ξ t ω with hV
  have hUm : MemLp U 2 μ := hxn.const_smul _
  have hVm : MemLp V 2 μ :=
    (memLp_finsetSum _ fun t ht => hξ t (mem_range.1 ht)).const_smul _
  -- the error along each path
  have hpath : ∀ ω, A ((n : ℝ)⁻¹ • ∑ t ∈ range n, x t ω - xstar) = U ω - V ω := fun ω =>
    pathwise A hb hη.ne' (x := fun t => x t ω) (ξ := fun t => ξ t ω) (fun t => hx t ω) hn
  simp_rw [hpath]
  -- the two mean squares
  set s := σ / √n with hs
  set ρ := R / (η * n) with hρ
  have hs0 : 0 ≤ s := div_nonneg hσ (Real.sqrt_nonneg _)
  have hρ0 : 0 ≤ ρ := div_nonneg hR (by positivity)
  have hBU : ∫ ω, ‖U ω‖ ^ 2 ∂μ ≤ ρ ^ 2 := by
    have e : ∀ ω, ‖U ω‖ ^ 2 = ((η * n)⁻¹) ^ 2 * ‖x 0 ω - x n ω‖ ^ 2 := fun ω => by
      rw [hU, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp_rw [e]
    rw [integral_const_mul, hρ, div_pow, div_eq_inv_mul, inv_pow]
    exact mul_le_mul_of_nonneg_left hRx (by positivity)
  have hAV : ∫ ω, ‖V ω‖ ^ 2 ∂μ ≤ s ^ 2 := by
    have e : ∀ ω, ‖V ω‖ ^ 2 = ((n : ℝ)⁻¹) ^ 2 * ‖∑ t ∈ range n, ξ t ω‖ ^ 2 := fun ω => by
      rw [hV, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp_rw [e]
    rw [integral_const_mul, integral_sq_norm_sum hξ horth, hs, div_pow,
      Real.sq_sqrt hnr.le]
    have hsum : ∑ t ∈ range n, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ n * σ ^ 2 := by
      calc ∑ t ∈ range n, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ ∑ t ∈ range n, σ ^ 2 :=
            sum_le_sum fun t ht => hσξ t (mem_range.1 ht)
        _ = n * σ ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
    rw [inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) hnr]
    nlinarith
  -- the sharp bound, through `θ = (s + δ) / (ρ + δ)` and `δ → 0`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set θ := (s + δ) / (ρ + δ) with hθ
  have hθ0 : 0 < θ := by positivity
  have hint : ∫ ω, ‖U ω - V ω‖ ^ 2 ∂μ ≤
      (1 + θ) * ∫ ω, ‖U ω‖ ^ 2 ∂μ + (1 + θ⁻¹) * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_sq_norm hUm).const_mul _) ((integrable_sq_norm hVm).const_mul _)]
    exact integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity)
      (((integrable_sq_norm hUm).const_mul _).add ((integrable_sq_norm hVm).const_mul _))
      (ae_of_all _ fun ω => norm_sub_sq_le hθ0)
  have hbound : (1 + θ) * ∫ ω, ‖U ω‖ ^ 2 ∂μ + (1 + θ⁻¹) * ∫ ω, ‖V ω‖ ^ 2 ∂μ ≤
      (s + ρ + 2 * δ) ^ 2 := by
    have h1 : (1 + θ) * ∫ ω, ‖U ω‖ ^ 2 ∂μ ≤ (1 + θ) * (ρ + δ) ^ 2 :=
      mul_le_mul_of_nonneg_left (hBU.trans (by nlinarith)) (by positivity)
    have h2 : (1 + θ⁻¹) * ∫ ω, ‖V ω‖ ^ 2 ∂μ ≤ (1 + θ⁻¹) * (s + δ) ^ 2 :=
      mul_le_mul_of_nonneg_left (hAV.trans (by nlinarith)) (by positivity)
    have h3 : (1 + θ) * (ρ + δ) ^ 2 + (1 + θ⁻¹) * (s + δ) ^ 2 = (s + ρ + 2 * δ) ^ 2 := by
      rw [hθ]
      field_simp
      ring
    linarith
  calc √(∫ ω, ‖U ω - V ω‖ ^ 2 ∂μ) ≤ √((s + ρ + 2 * δ) ^ 2) :=
        Real.sqrt_le_sqrt (hint.trans hbound)
    _ = s + ρ + ε := by rw [Real.sqrt_sq (by positivity), hδ]; ring

/-- **The mean square error of the last iterate of a constant step.** Let $E$ be a real inner
product space, let $A : E \to E$ be a continuous linear map, let $b, x^* \in E$ with $A x^* = b$,
and let $\eta$ be a real number. On a probability space, let random $x_0, x_1, \dots$ and
$\xi_0, \xi_1, \dots$ in $E$ satisfy $x_{t+1} = x_t - \eta (A x_t - b + \xi_t)$ along every
outcome, with $x_0$ and every $\xi_t$ square integrable and
$\mathbb{E}\langle (x_t - x^*) - \eta A (x_t - x^*), \xi_t \rangle = 0$ for every $t$. Then:

1. if $0 \le q < 1$, $\|v - \eta A v\| \le q \|v\|$ for every $v \in E$, and
   $\mathbb{E}\|\xi_t\|^2 \le \sigma^2$ for every $t$, then for every $n$,
   $\mathbb{E}\|x_n - x^*\|^2 \le q^{2n} \mathbb{E}\|x_0 - x^*\|^2 + \eta^2 \sigma^2 / (1 - q^2)$;
2. if $A v = a v$ for every $v \in E$, $0 < \eta a < 2$, and $\mathbb{E}\|\xi_t\|^2 = \sigma^2$ for
   every $t$, then $\mathbb{E}\|x_n - x^*\|^2$ tends to $\eta \sigma^2 / (a (2 - \eta a))$ as $n$
   tends to infinity, and this limit is positive when $\sigma \ne 0$: the mean square error of
   the last iterate does not tend to $0$.

Source: derived here. Background: B. T. Polyak and A. B. Juditsky, *Acceleration of
Stochastic Approximation by Averaging*, SIAM Journal on Control and Optimization 30, 1992 (not
read; unverified). -/
theorem constant_step_iterate (A : E →L[ℝ] E) {b xstar : E} (hb : A xstar = b)
    [IsProbabilityMeasure μ] {η : ℝ} (x ξ : ℕ → Ω → E)
    (hx : ∀ t ω, x (t + 1) ω = x t ω - η • (A (x t ω) - b + ξ t ω)) (hx0 : MemLp (x 0) 2 μ)
    (hξ : ∀ t, MemLp (ξ t) 2 μ)
    (horth : ∀ t, ∫ ω, ⟪(x t ω - xstar) - η • A (x t ω - xstar), ξ t ω⟫ ∂μ = 0) :
    (∀ q σ : ℝ, 0 ≤ q → q < 1 → (∀ v, ‖v - η • A v‖ ≤ q * ‖v‖) →
      (∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ σ ^ 2) → ∀ n,
      ∫ ω, ‖x n ω - xstar‖ ^ 2 ∂μ ≤
        q ^ (2 * n) * ∫ ω, ‖x 0 ω - xstar‖ ^ 2 ∂μ + η ^ 2 * σ ^ 2 / (1 - q ^ 2)) ∧
    (∀ a σ : ℝ, (∀ v, A v = a • v) → 0 < η * a → η * a < 2 →
      (∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ = σ ^ 2) →
      Tendsto (fun n => ∫ ω, ‖x n ω - xstar‖ ^ 2 ∂μ) atTop
        (𝓝 (η * σ ^ 2 / (a * (2 - η * a)))) ∧
      (σ ≠ 0 → 0 < η * σ ^ 2 / (a * (2 - η * a)))) := by
  -- the iterates are square integrable
  have hxm : ∀ t, MemLp (x t) 2 μ := by
    intro t
    induction t with
    | zero => exact hx0
    | succ t ih =>
      have e : x (t + 1) = fun ω => x t ω - η • (A (x t ω) - b + ξ t ω) := funext (hx t)
      rw [e]
      exact ih.sub ((((A.comp_memLp' ih).sub (memLp_const b)).add (hξ t)).const_smul η)
  have hem : ∀ t, MemLp (fun ω => x t ω - xstar) 2 μ := fun t => (hxm t).sub (memLp_const xstar)
  have hwm : ∀ t, MemLp (fun ω => (x t ω - xstar) - η • A (x t ω - xstar)) 2 μ := fun t =>
    (hem t).sub ((A.comp_memLp' (hem t)).const_smul η)
  -- one step: the noise is orthogonal to the contracted error
  have hstep : ∀ t, ∫ ω, ‖x (t + 1) ω - xstar‖ ^ 2 ∂μ =
      ∫ ω, ‖(x t ω - xstar) - η • A (x t ω - xstar)‖ ^ 2 ∂μ +
        η ^ 2 * ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ := by
    intro t
    have hpt : ∀ ω, ‖x (t + 1) ω - xstar‖ ^ 2 =
        ‖(x t ω - xstar) - η • A (x t ω - xstar)‖ ^ 2 -
          2 * η * ⟪(x t ω - xstar) - η • A (x t ω - xstar), ξ t ω⟫ +
            η ^ 2 * ‖ξ t ω‖ ^ 2 := fun ω => by
      have e : x (t + 1) ω - xstar = ((x t ω - xstar) - η • A (x t ω - xstar)) - η • ξ t ω := by
        rw [hx t ω, map_sub, hb]
        module
      rw [e, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [hpt]
    have i1 := integrable_sq_norm (hwm t)
    have i2 := (integrable_inner_of_memLp (hwm t) (hξ t)).const_mul (2 * η)
    have i3 := (integrable_sq_norm (hξ t)).const_mul (η ^ 2)
    have i12 : Integrable (fun ω => ‖(x t ω - xstar) - η • A (x t ω - xstar)‖ ^ 2 -
        2 * η * ⟪(x t ω - xstar) - η • A (x t ω - xstar), ξ t ω⟫) μ := i1.sub i2
    rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul, horth t]
    ring
  refine ⟨fun q σ hq0 hq1 hq hσ n => ?_, fun a σ hA hηa0 hηa2 hσ => ?_⟩
  · -- a contraction: the mean square error stays bounded
    have hq2 : q ^ 2 < 1 := by nlinarith
    set C := η ^ 2 * σ ^ 2 / (1 - q ^ 2) with hC
    have hCeq : q ^ 2 * C + η ^ 2 * σ ^ 2 = C := by
      rw [hC]
      field_simp
      ring
    induction n with
    | zero => simp only [mul_zero, pow_zero, one_mul]; linarith [show 0 ≤ C by positivity]
    | succ n ih =>
      have h1 : ∫ ω, ‖(x n ω - xstar) - η • A (x n ω - xstar)‖ ^ 2 ∂μ ≤
          q ^ 2 * ∫ ω, ‖x n ω - xstar‖ ^ 2 ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono (integrable_sq_norm (hwm n))
          ((integrable_sq_norm (hem n)).const_mul _) fun ω => ?_
        have := hq (x n ω - xstar)
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
      rw [hstep n]
      have h2 := mul_le_mul_of_nonneg_left (hσ n) (sq_nonneg η)
      have h3 := mul_le_mul_of_nonneg_left ih (sq_nonneg q)
      calc _ ≤ q ^ 2 * ∫ ω, ‖x n ω - xstar‖ ^ 2 ∂μ + η ^ 2 * σ ^ 2 := by linarith
        _ ≤ q ^ 2 * (q ^ (2 * n) * ∫ ω, ‖x 0 ω - xstar‖ ^ 2 ∂μ + C) + η ^ 2 * σ ^ 2 := by
            linarith
        _ = q ^ (2 * (n + 1)) * ∫ ω, ‖x 0 ω - xstar‖ ^ 2 ∂μ + C := by
            rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
            linarith [hCeq]
  · -- a multiple of the identity: an exact recursion with a positive limit
    have hη0 : η ≠ 0 := by rintro rfl; simp at hηa0
    have ha0 : a ≠ 0 := by rintro rfl; simp at hηa0
    set c := (1 - η * a) ^ 2 with hc
    have hc0 : 0 ≤ c := sq_nonneg _
    have hc1 : c < 1 := by rw [hc]; nlinarith
    set d := η ^ 2 * σ ^ 2 with hd
    set L := d / (1 - c) with hL
    have hrec : ∀ t, ∫ ω, ‖x (t + 1) ω - xstar‖ ^ 2 ∂μ =
        c * ∫ ω, ‖x t ω - xstar‖ ^ 2 ∂μ + d := fun t => by
      rw [hstep t, hσ t, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have e : (x t ω - xstar) - η • A (x t ω - xstar) = (1 - η * a) • (x t ω - xstar) := by
        rw [hA]
        module
      simp only
      rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hform : ∀ t, ∫ ω, ‖x t ω - xstar‖ ^ 2 ∂μ =
        c ^ t * (∫ ω, ‖x 0 ω - xstar‖ ^ 2 ∂μ - L) + L := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [hrec t, ih, pow_succ]
        have : c * L + d = L := by rw [hL]; field_simp; ring
        linarith
    have hLeq : L = η * σ ^ 2 / (a * (2 - η * a)) := by
      rw [hL, hd, hc, show 1 - (1 - η * a) ^ 2 = η * a * (2 - η * a) by ring]
      have h2 : 2 - η * a ≠ 0 := by linarith
      field_simp
    refine ⟨?_, fun hσ0 => ?_⟩
    · rw [← hLeq, show (fun n => ∫ ω, ‖x n ω - xstar‖ ^ 2 ∂μ) =
        fun n => c ^ n * (∫ ω, ‖x 0 ω - xstar‖ ^ 2 ∂μ - L) + L from funext hform]
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const
        (∫ ω, ‖x 0 ω - xstar‖ ^ 2 ∂μ - L)
      simpa using this.add_const L
    · rw [← hLeq, hL]
      have hd0 : 0 < d := by rw [hd]; positivity
      exact div_pos hd0 (by linarith)

end Cslib.MachineLearning.StochasticApproximation.AveragedIterates
