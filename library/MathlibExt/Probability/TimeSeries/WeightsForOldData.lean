/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MathlibExt.Probability.Statistics.LinearModel.ResidualVarianceUnbiased

/-!
# Weights for old data

The quantity to estimate moves slowly: a reward changes, a policy improves, users change. How much
should an observation of age $k$ count: all the same within a window, or less and less?

The observation of age $k$ is $\theta_k + \varepsilon_k$, the present value is $\theta_0$, the
quantity moves by at most $\delta$ per step, and the noises have mean $0$ and variance $s^2$ and are
pairwise uncorrelated. The estimate is $\sum_k w_k (\theta_k + \varepsilon_k)$ with weights
$w_k \ge 0$ of sum $1$ and finite mean age $L = \sum_k k\,w_k$. The mean squared error is computed
for finitely many observations; for an infinite past only the bias is bounded.

* `meanAge`, `windowWeights`, `exponentialWeights`, `linearWeights`: the mean age, the window of $n$
  observations, the weights $(1 - b)\,b^k$ and the weights proportional to $n - k$ for $k < n$.
* `worst_mean_squared_error`: the bias is at most $\delta L$, attained when the quantity moves at
  full speed in one direction, and for finitely many observations the mean squared error is the
  square of the bias plus $s^2 \sum_k w_k^2$. So the largest mean squared error over such quantities
  is $\delta^2 L^2 + s^2 \sum_k w_k^2$.
* `window_and_exponential`: for $n \ge 1$, the window of $n$ observations and the exponential
  weights with $b = (n - 1)/(n + 1)$ have the same mean age $(n - 1)/2$ and the same sum of squares
  $1/n$; all windows and all exponential weights satisfy $\sum_k w_k^2 = 1/(2L + 1)$.
* `linear_weights_best`: for $n \ge 1$, the linearly decreasing weights are the only ones with the
  least $\sum_k w_k^2$ among the weights of mean age at most $(n - 1)/3$, and no weights of finite
  mean age $L$ have $\sum_k w_k^2$ below $8/(9(2L + 1))$, where $8/9$ cannot be improved.

**Reading.** The largest mean squared error depends on the weights only through the mean age and the
sum of the squares. A window and the exponential weights of the same mean age have the same two
numbers. At a given mean age all weights have at least $8/9$ of the sum of squares of the
exponential weights. Nothing is claimed for correlated noises, for a random drift with independent
steps, on the choice of the weights when $\delta$ is unknown, or on the least sum of squares for
mean ages other than $(n - 1)/3$.

## References

* G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed., Duxbury (2002), equation (7.3.1)
  (not read; unverified).
* J. F. Muth, *Optimal Properties of Exponentially Weighted Forecasts*, Journal of the American
  Statistical Association 55, 1960 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.TimeSeries.WeightsForOldData

open Finset MeasureTheory Filter Topology
open scoped Matrix

/-- **Mean age of weights.** For real weights $w_0, w_1, w_2, \dots$, where $w_k$ is the weight of
the observation of age $k$, the mean age is $\sum_{k \ge 0} k\,w_k$, the sum of the series, and $0$
when the series is not summable.

Source: introduced here. -/
noncomputable def meanAge (w : ℕ → ℝ) : ℝ := ∑' k : ℕ, (k : ℝ) * w k

/-- **Window of $n$ observations.** For $n \ge 1$, the window weights give the weight $1/n$ to each
of the observations of ages $0, 1, \dots, n - 1$ and the weight $0$ to the older ones.

Source: introduced here. -/
noncomputable def windowWeights (n k : ℕ) : ℝ := if k < n then 1 / n else 0

/-- **Exponential weights.** For a real number $b$, the exponential weights give the weight
$(1 - b)\,b^k$ to the observation of age $k$; for $0 \le b < 1$ they are the weights of the
exponential average with forgetting factor $b$, and $b = 0$ gives the window of one observation.

Source: introduced here. -/
noncomputable def exponentialWeights (b : ℝ) (k : ℕ) : ℝ := (1 - b) * b ^ k

/-- **Linearly decreasing weights.** For $n \ge 1$, the linear weights give the weight
$2(n - k)/(n(n + 1))$ to the observation of age $k < n$ and the weight $0$ to the older ones.

Source: introduced here. -/
noncomputable def linearWeights (n k : ℕ) : ℝ :=
  if k < n then 2 * ((n : ℝ) - k) / (n * (n + 1)) else 0

/-! ### The error of a weighted average -/

-- A quantity that moves by at most `δ` per step moves by at most `δ k` in `k` steps.
private theorem abs_sub_le {θ : ℕ → ℝ} {δ : ℝ} (hθ : ∀ k, |θ (k + 1) - θ k| ≤ δ) (k : ℕ) :
    |θ k - θ 0| ≤ δ * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc |θ (k + 1) - θ 0| = |(θ (k + 1) - θ k) + (θ k - θ 0)| := by ring_nf
      _ ≤ |θ (k + 1) - θ k| + |θ k - θ 0| := abs_add_le _ _
      _ ≤ δ + δ * k := add_le_add (hθ k) ih
      _ = δ * ((k + 1 : ℕ) : ℝ) := by push_cast; ring

-- The mean of the squared error of a weighted average with uncorrelated centred noises.
private theorem integral_sq_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} (w θ : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (s : ℝ)
    (hi : ∀ k < N, Integrable (ε k) μ)
    (hii : ∀ j < N, ∀ k < N, Integrable (fun ω => ε j ω * ε k ω) μ)
    (h0 : ∀ k < N, ∫ ω, ε k ω ∂μ = 0)
    (h2 : ∀ j < N, ∀ k < N, ∫ ω, ε j ω * ε k ω ∂μ = if j = k then s ^ 2 else 0) :
    ∫ ω, (∑ k ∈ range N, w k * (θ k + ε k ω) - θ 0) ^ 2 ∂μ =
      (∑ k ∈ range N, w k * θ k - θ 0) ^ 2 + s ^ 2 * ∑ k ∈ range N, w k ^ 2 := by
  set b := ∑ k ∈ range N, w k * θ k - θ 0 with hb
  let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => w i * w j
  let e : Ω → Fin N → ℝ := fun ω i => ε i ω
  have hdot : ∀ ω, e ω ⬝ᵥ M *ᵥ e ω =
      ∑ i : Fin N, ∑ j : Fin N, (w i * w j) * (ε i ω * ε j ω) := fun ω => by
    simp only [dotProduct, Matrix.mulVec, M, e, Matrix.of_apply, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hsq : ∀ ω, (∑ k ∈ range N, w k * ε k ω) ^ 2 = e ω ⬝ᵥ M *ᵥ e ω := fun ω => by
    rw [hdot, ← Fin.sum_univ_eq_sum_range (fun k => w k * ε k ω), sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hpt : ∀ ω, (∑ k ∈ range N, w k * (θ k + ε k ω) - θ 0) ^ 2 =
      b ^ 2 + (2 * b * ∑ k ∈ range N, w k * ε k ω + e ω ⬝ᵥ M *ᵥ e ω) := fun ω => by
    have e1 : ∑ k ∈ range N, w k * (θ k + ε k ω) - θ 0 = b + ∑ k ∈ range N, w k * ε k ω := by
      simp only [hb, mul_add, sum_add_distrib]
      ring
    rw [← hsq, e1]
    ring
  have hZ : Integrable (fun ω => ∑ k ∈ range N, w k * ε k ω) μ :=
    integrable_finsetSum _ fun k hk => (hi k (mem_range.1 hk)).const_mul _
  have hZ0 : ∫ ω, ∑ k ∈ range N, w k * ε k ω ∂μ = 0 := by
    rw [integral_finsetSum _ fun k hk => (hi k (mem_range.1 hk)).const_mul _]
    exact sum_eq_zero fun k hk => by rw [integral_const_mul, h0 k (mem_range.1 hk), mul_zero]
  have hQ : Integrable (fun ω => e ω ⬝ᵥ M *ᵥ e ω) μ := by
    simp only [hdot]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hii i i.2 j j.2).const_mul _
  have hQ0 : ∫ ω, e ω ⬝ᵥ M *ᵥ e ω ∂μ = s ^ 2 * ∑ k ∈ range N, w k ^ 2 := by
    rw [MathlibExt.Probability.Statistics.LinearModel.integral_dotProduct (ε := e) s
      (fun i j : Fin N => hii i i.2 j j.2)
      (fun i j : Fin N => by simp [e, h2 i i.2 j j.2, Fin.ext_iff]) M,
      ← Fin.sum_univ_eq_sum_range (fun k => w k ^ 2)]
    simp [Matrix.trace, M, sq]
  have hZQ : Integrable (fun ω => 2 * b * ∑ k ∈ range N, w k * ε k ω + e ω ⬝ᵥ M *ᵥ e ω) μ :=
    (hZ.const_mul _).add hQ
  simp only [hpt]
  rw [integral_add (integrable_const _) hZQ, integral_const,
    integral_add (hZ.const_mul _) hQ, integral_const_mul, hZ0, hQ0]
  simp [Measure.real]

/-- **For weights $w \ge 0$ of sum $1$ and finite mean age $L$ and a quantity that moves by at most
$\delta$ per step, the bias of the weighted average is at most $\delta L$; for finitely many
observations this bound is attained when the quantity moves at full speed in one direction, and with
pairwise uncorrelated noises of mean $0$ and variance $s^2$ the mean squared error is the square of
the bias plus $s^2 \sum_k w_k^2$.** A quantity takes the value $\theta_k$ at age $k$, so that
$\theta_0$ is its present value, and the observation of age $k$ is $\theta_k + \varepsilon_k$. The
estimate of $\theta_0$ from the observations of ages $k < N$ is
$\sum_{k<N} w_k (\theta_k + \varepsilon_k)$. Then:

1. if $w_k \ge 0$ for $k < N$, $\sum_{k<N} w_k = 1$ and $|\theta_{k+1} - \theta_k| \le \delta$ for
   every $k$, then $|\sum_{k<N} w_k \theta_k - \theta_0| \le \delta \sum_{k<N} k\,w_k$;
2. if $\sum_{k<N} w_k = 1$, then for every real $c$ the quantity $\theta_k = c + \delta k$ has
   $\sum_{k<N} w_k \theta_k - \theta_0 = \delta \sum_{k<N} k\,w_k$;
3. for random variables $\varepsilon_k$, $k < N$, on a probability space, integrable with integrable
   products $\varepsilon_j \varepsilon_k$, with $E$ the mean, $E[\varepsilon_k] = 0$,
   $E[\varepsilon_k^2] = s^2$ and $E[\varepsilon_j \varepsilon_k] = 0$ for $j \ne k$, and for all
   real weights and values $\theta_k$, the mean of
   $(\sum_{k<N} w_k (\theta_k + \varepsilon_k) - \theta_0)^2$ is
   $(\sum_{k<N} w_k \theta_k - \theta_0)^2 + s^2 \sum_{k<N} w_k^2$;
4. for infinitely many observations, if $w_k \ge 0$ for every $k$, $\sum_k w_k = 1$, the series
   $\sum_k k\,w_k$ converges and $|\theta_{k+1} - \theta_k| \le \delta$ for every $k$, then the
   series $\sum_k w_k \theta_k$ converges and $|\sum_k w_k \theta_k - \theta_0| \le \delta L$ with
   $L = \sum_k k\,w_k$.

The noises need not be independent, only pairwise uncorrelated, and $\delta \ge 0$ follows from the
condition on the steps.

Source: derived here, except that in item 3 the split of the mean squared error into the square of
the bias and the variance is known: G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed.,
Duxbury (2002), equation (7.3.1) (not read; unverified). That the exponentially weighted average is
the best forecast of a random walk observed with noise is shown in J. F. Muth, *Optimal Properties
of Exponentially Weighted Forecasts*, Journal of the American Statistical Association 55, 1960 (not
read; unverified). -/
theorem worst_mean_squared_error {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {w : ℕ → ℝ} {δ : ℝ} :
    ((∀ k < N, 0 ≤ w k) → ∑ k ∈ range N, w k = 1 → ∀ θ : ℕ → ℝ,
      (∀ k, |θ (k + 1) - θ k| ≤ δ) →
        |∑ k ∈ range N, w k * θ k - θ 0| ≤ δ * ∑ k ∈ range N, (k : ℝ) * w k) ∧
    (∑ k ∈ range N, w k = 1 → ∀ c : ℝ,
      ∑ k ∈ range N, w k * (c + δ * k) - c = δ * ∑ k ∈ range N, (k : ℝ) * w k) ∧
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (ε : ℕ → Ω → ℝ) (s : ℝ),
      (∀ k < N, Integrable (ε k) μ) →
      (∀ j < N, ∀ k < N, Integrable (fun ω => ε j ω * ε k ω) μ) →
      (∀ k < N, ∫ ω, ε k ω ∂μ = 0) →
      (∀ j < N, ∀ k < N, ∫ ω, ε j ω * ε k ω ∂μ = if j = k then s ^ 2 else 0) → ∀ θ : ℕ → ℝ,
        ∫ ω, (∑ k ∈ range N, w k * (θ k + ε k ω) - θ 0) ^ 2 ∂μ =
          (∑ k ∈ range N, w k * θ k - θ 0) ^ 2 + s ^ 2 * ∑ k ∈ range N, w k ^ 2) ∧
    ((∀ k, 0 ≤ w k) → ∑' k, w k = 1 → Summable (fun k : ℕ => (k : ℝ) * w k) → ∀ θ : ℕ → ℝ,
      (∀ k, |θ (k + 1) - θ k| ≤ δ) →
        Summable (fun k => w k * θ k) ∧ |∑' k, w k * θ k - θ 0| ≤ δ * meanAge w) := by
  refine ⟨fun hw0 hw1 θ hθ => ?_, fun hw1 c => ?_,
    fun μ _ ε s hi hii h0 h2 θ => integral_sq_error μ w θ ε s hi hii h0 h2,
    fun hw0 hw1 hL θ hθ => ?_⟩
  · -- the bias
    have e0 : ∑ k ∈ range N, w k * (θ k - θ 0) =
        ∑ k ∈ range N, w k * θ k - (∑ k ∈ range N, w k) * θ 0 := by
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    have e : ∑ k ∈ range N, w k * θ k - θ 0 = ∑ k ∈ range N, w k * (θ k - θ 0) := by
      rw [e0, hw1, one_mul]
    rw [e, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [abs_mul, abs_of_nonneg (hw0 k (mem_range.1 hk))]
    nlinarith [abs_sub_le hθ k, hw0 k (mem_range.1 hk)]
  · -- the bias is attained
    have e0 : ∑ k ∈ range N, w k * (c + δ * k) =
        c * ∑ k ∈ range N, w k + δ * ∑ k ∈ range N, (k : ℝ) * w k := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [e0, hw1]
    ring
  · -- the bias for infinitely many observations
    have hδ : 0 ≤ δ := (abs_nonneg _).trans (hθ 0)
    have hw : Summable w := by
      by_contra h
      rw [tsum_eq_zero_of_not_summable h] at hw1
      exact zero_ne_one hw1
    have hbound : ∀ k, |w k * (θ k - θ 0)| ≤ δ * ((k : ℝ) * w k) := fun k => by
      rw [abs_mul, abs_of_nonneg (hw0 k)]
      nlinarith [abs_sub_le hθ k, hw0 k]
    have hs : Summable fun k => w k * (θ k - θ 0) :=
      Summable.of_norm_bounded (hL.mul_left δ) fun k => by
        simpa [Real.norm_eq_abs] using hbound k
    have hsθ : Summable fun k => w k * θ k := by
      have := hs.add (hw.mul_right (θ 0))
      exact this.congr fun k => by ring
    refine ⟨hsθ, ?_⟩
    have e : ∑' k, w k * θ k - θ 0 = ∑' k, w k * (θ k - θ 0) := by
      rw [show (fun k => w k * (θ k - θ 0)) = fun k => w k * θ k - w k * θ 0 by
        funext k; ring, Summable.tsum_sub hsθ (hw.mul_right _), tsum_mul_right, hw1, one_mul]
    rw [e, meanAge, ← tsum_mul_left]
    have h1 : |∑' k, w k * (θ k - θ 0)| ≤ ∑' k, |w k * (θ k - θ 0)| := by
      have := norm_tsum_le_tsum_norm (f := fun k => w k * (θ k - θ 0))
        (by simpa [Real.norm_eq_abs] using hs.abs)
      simpa [Real.norm_eq_abs] using this
    exact h1.trans (hs.abs.tsum_le_tsum hbound (hL.mul_left δ))

/-! ### Windows and exponential weights -/

-- The sum of the first `n` ages.
private theorem sum_range_cast (n : ℕ) : ∑ k ∈ range n, (k : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

-- The sum of the squares of the first `n` ages.
private theorem sum_range_cast_sq (n : ℕ) :
    ∑ k ∈ range n, (k : ℝ) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

-- A sum over all ages of a function that vanishes from age `n` on.
private theorem tsum_of_lt {f : ℕ → ℝ} {n : ℕ} (h : ∀ k, n ≤ k → f k = 0) :
    ∑' k, f k = ∑ k ∈ range n, f k :=
  tsum_eq_sum fun k hk => h k (not_lt.1 fun h' => hk (mem_range.2 h'))

-- The sums of the window weights, of their ages and of their squares.
private theorem window_sums {n : ℕ} (hn : 1 ≤ n) :
    ∑' k, windowWeights n k = 1 ∧ meanAge (windowWeights n) = ((n : ℝ) - 1) / 2 ∧
      ∑' k, windowWeights n k ^ 2 = 1 / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hz : ∀ (g : ℕ → ℝ → ℝ), (∀ k, g k 0 = 0) → ∀ k, n ≤ k → g k (windowWeights n k) = 0 :=
    fun g hg k hk => by simp [windowWeights, not_lt.2 hk, hg]
  refine ⟨?_, ?_, ?_⟩
  · rw [tsum_of_lt (hz (fun _ x => x) (fun _ => rfl))]
    rw [sum_congr rfl fun k hk => show windowWeights n k = 1 / n by
      simp [windowWeights, mem_range.1 hk]]
    simp [hn']
  · rw [meanAge, tsum_of_lt (hz (fun k x => (k : ℝ) * x) (fun _ => mul_zero _))]
    rw [sum_congr rfl fun (k : ℕ) hk => show (k : ℝ) * windowWeights n k = (k : ℝ) * (1 / n) by
      simp [windowWeights, mem_range.1 hk], ← sum_mul, sum_range_cast]
    field_simp
  · rw [tsum_of_lt (hz (fun _ x => x ^ 2) (fun _ => by ring))]
    rw [sum_congr rfl fun k hk => show windowWeights n k ^ 2 = (1 / n) ^ 2 by
      simp [windowWeights, mem_range.1 hk]]
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp

-- The sums of the exponential weights, of their ages and of their squares.
private theorem exponential_sums {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∑' k, exponentialWeights b k = 1 ∧
      Summable (fun k : ℕ => (k : ℝ) * exponentialWeights b k) ∧
      meanAge (exponentialWeights b) = b / (1 - b) ∧
      ∑' k, exponentialWeights b k ^ 2 = (1 - b) / (1 + b) := by
  have h1 : (1 - b) ≠ 0 := by linarith
  have hnorm : ‖b‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hb0]; exact hb1
  have hsum := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [exponentialWeights]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hb0 hb1, mul_inv_cancel₀ h1]
  · exact (hsum.summable.mul_left (1 - b)).congr fun k => by
      simp only [exponentialWeights]; ring
  · rw [meanAge]
    have e : (fun k : ℕ => (k : ℝ) * exponentialWeights b k) =
        fun k : ℕ => (1 - b) * ((k : ℝ) * b ^ k) := funext fun k => by
      simp only [exponentialWeights]; ring
    rw [e, tsum_mul_left, hsum.tsum_eq]
    field_simp
  · have e : (fun k => exponentialWeights b k ^ 2) = fun k => (1 - b) ^ 2 * (b ^ 2) ^ k :=
      funext fun k => by simp only [exponentialWeights]; ring
    have hb2 : b ^ 2 < 1 := by nlinarith
    rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hb2]
    have h2 : (1 - b ^ 2) ≠ 0 := by nlinarith
    have h3 : (1 + b) ≠ 0 := by linarith
    field_simp
    ring

/-- **For $n \ge 1$, a window of $n$ observations and the exponential average with
$b = (n - 1)/(n + 1)$ have the same mean age and the same sum of squares, and both satisfy
$\sum_k w_k^2 = 1/(2L + 1)$, with $L$ the mean age.** The weight $w_k$ is that of the observation
of age $k = 0, 1, 2, \dots$, and the mean age is $\sum_k k\,w_k$. Then:

1. for $n \ge 1$, the window of $n$ observations has weights of sum $1$, mean age $(n - 1)/2$ and
   $\sum_k w_k^2 = 1/n = 1/(2L + 1)$;
2. for $0 \le b < 1$, the weights $(1 - b)\,b^k$ have sum $1$, the series $\sum_k k\,(1 - b)\,b^k$
   converges, the mean age is $b/(1 - b)$ and $\sum_k w_k^2 = (1 - b)/(1 + b) = 1/(2L + 1)$;
3. for $n \ge 1$ and $b = (n - 1)/(n + 1)$, the exponential weights have the same mean age and the
   same sum of squares as the window of $n$ observations.

Source: derived here. That the exponentially weighted average is the best forecast of a random walk
observed with noise is shown in J. F. Muth, *Optimal Properties of Exponentially Weighted
Forecasts*, Journal of the American Statistical Association 55, 1960 (not read; unverified). -/
theorem window_and_exponential :
    (∀ {n : ℕ}, 1 ≤ n → ∑' k, windowWeights n k = 1 ∧
      meanAge (windowWeights n) = ((n : ℝ) - 1) / 2 ∧
      ∑' k, windowWeights n k ^ 2 = 1 / n ∧
      ∑' k, windowWeights n k ^ 2 = 1 / (2 * meanAge (windowWeights n) + 1)) ∧
    (∀ {b : ℝ}, 0 ≤ b → b < 1 → ∑' k, exponentialWeights b k = 1 ∧
      Summable (fun k : ℕ => (k : ℝ) * exponentialWeights b k) ∧
      meanAge (exponentialWeights b) = b / (1 - b) ∧
      ∑' k, exponentialWeights b k ^ 2 = (1 - b) / (1 + b) ∧
      ∑' k, exponentialWeights b k ^ 2 = 1 / (2 * meanAge (exponentialWeights b) + 1)) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      meanAge (exponentialWeights (((n : ℝ) - 1) / (n + 1))) = meanAge (windowWeights n) ∧
      ∑' k, exponentialWeights (((n : ℝ) - 1) / (n + 1)) k ^ 2 = ∑' k, windowWeights n k ^ 2) := by
  refine ⟨fun {n} hn => ?_, fun {b} hb0 hb1 => ?_, fun {n} hn => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := window_sums hn
    refine ⟨h1, h2, h3, ?_⟩
    rw [h3, h2]
    congr 1
    ring
  · obtain ⟨h1, h2, h3, h4⟩ := exponential_sums hb0 hb1
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [h4, h3]
    have : (1 - b) ≠ 0 := by linarith
    have : (1 + b) ≠ 0 := by linarith
    field_simp
    ring
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hb0 : 0 ≤ ((n : ℝ) - 1) / (n + 1) := div_nonneg (by linarith) (by linarith)
    have hb1 : ((n : ℝ) - 1) / (n + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    obtain ⟨_, _, e3, e4⟩ := exponential_sums hb0 hb1
    obtain ⟨_, w2, w3⟩ := window_sums hn
    rw [e3, e4, w2, w3]
    have : (n : ℝ) + 1 ≠ 0 := by linarith
    have : (n : ℝ) ≠ 0 := by linarith
    constructor
    · field_simp
      ring
    · field_simp
      ring

/-! ### Linearly decreasing weights -/

-- The linear weights are `a - c k` before age `n`, with `a = 2/(n + 1)` and `c = 2/(n(n + 1))`.
private theorem linear_eq {n k : ℕ} (hk : k < n) :
    linearWeights n k = 2 / (n + 1) - 2 / (n * (n + 1)) * k := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [linearWeights, hk, ↓reduceIte]
  field_simp

-- From age `n` on, `a - c k ≤ 0`.
private theorem linear_tail {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) * (n + 1)) * k ≤ 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (n : ℝ) ≤ k := by exact_mod_cast hk
  have e : 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) * (n + 1)) * k =
      2 * ((n : ℝ) - k) / ((n : ℝ) * (n + 1)) := by
    field_simp
  rw [e]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

-- The sums of the linear weights, of their ages and of their squares.
private theorem linear_sums {n : ℕ} (hn : 1 ≤ n) :
    ∑' k, linearWeights n k = 1 ∧ meanAge (linearWeights n) = ((n : ℝ) - 1) / 3 ∧
      ∑' k, linearWeights n k ^ 2 = 2 * (2 * n + 1) / (3 * n * (n + 1)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hz : ∀ (g : ℕ → ℝ → ℝ), (∀ k, g k 0 = 0) → ∀ k, n ≤ k → g k (linearWeights n k) = 0 :=
    fun g hg k hk => by simp [linearWeights, not_lt.2 hk, hg]
  refine ⟨?_, ?_, ?_⟩
  · rw [tsum_of_lt (hz (fun _ x => x) (fun _ => rfl)),
      sum_congr rfl fun k hk => linear_eq (mem_range.1 hk), sum_sub_distrib, ← mul_sum,
      sum_range_cast, sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  · rw [meanAge, tsum_of_lt (hz (fun k x => (k : ℝ) * x) (fun _ => mul_zero _)),
      sum_congr rfl fun (k : ℕ) hk => show (k : ℝ) * linearWeights n k =
        2 / ((n : ℝ) + 1) * k - 2 / ((n : ℝ) * (n + 1)) * k ^ 2 by
          rw [linear_eq (mem_range.1 hk)]; ring,
      sum_sub_distrib, ← mul_sum, ← mul_sum, sum_range_cast, sum_range_cast_sq]
    field_simp
    ring
  · rw [tsum_of_lt (hz (fun _ x => x ^ 2) (fun _ => by ring)),
      sum_congr rfl fun (k : ℕ) hk => show linearWeights n k ^ 2 =
        (2 / ((n : ℝ) + 1)) ^ 2 - 2 * (2 / ((n : ℝ) + 1)) * (2 / ((n : ℝ) * (n + 1))) * k +
          (2 / ((n : ℝ) * (n + 1))) ^ 2 * k ^ 2 by rw [linear_eq (mem_range.1 hk)]; ring,
      sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
      ← mul_sum, sum_range_cast, sum_range_cast_sq]
    field_simp
    ring

-- Weights of sum `1` are summable, at most `1`, and their squares are summable.
private theorem weights_facts {u : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k) (hu1 : ∑' k, u k = 1) :
    Summable u ∧ (∀ k, u k ≤ 1) ∧ Summable (fun k => u k ^ 2) := by
  have hu : Summable u := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h] at hu1
    exact zero_ne_one hu1
  have hle : ∀ k, u k ≤ 1 := fun k => hu1 ▸ hu.le_tsum k fun j _ => hu0 j
  exact ⟨hu, hle, Summable.of_nonneg_of_le (fun k => sq_nonneg _)
    (fun k => by nlinarith [hu0 k, hle k]) hu⟩

-- For weights `u` of sum `1`, a sum over the first `J` ages of `u_k (m - k)` with `m ≤ J` is at
-- least `m` minus the mean age, and the squares of `u` over these ages sum to at most the whole
-- sum of squares.
private theorem head_bounds {u : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k) (hu1 : ∑' k, u k = 1)
    (hL : Summable (fun k : ℕ => (k : ℝ) * u k)) {a c : ℝ} {J : ℕ}
    (hJ : ∀ k, J ≤ k → a - c * k ≤ 0) :
    a - c * meanAge u ≤ ∑ k ∈ range J, u k * (a - c * k) ∧
      ∑ k ∈ range J, u k ^ 2 ≤ ∑' k, u k ^ 2 ∧
      (∑' k, u k ^ 2 = ∑ k ∈ range J, u k ^ 2 → ∀ k, J ≤ k → u k = 0) := by
  obtain ⟨hu, _, hu2⟩ := weights_facts hu0 hu1
  have hf : Summable fun k : ℕ => u k * (a - c * k) :=
    ((hu.mul_left a).sub (hL.mul_left c)).congr fun k => by ring
  have hall : ∑' k, u k * (a - c * k) = a - c * meanAge u := by
    rw [show (fun k : ℕ => u k * (a - c * k)) = fun k => a * u k - c * ((k : ℝ) * u k) by
      funext k; ring, Summable.tsum_sub (hu.mul_left a) (hL.mul_left c), tsum_mul_left,
      tsum_mul_left, hu1, mul_one, meanAge]
  have hsplit := Summable.sum_add_tsum_nat_add J hf
  have htail : ∑' i, u (i + J) * (a - c * ((i + J : ℕ) : ℝ)) ≤ 0 :=
    tsum_nonpos fun i => mul_nonpos_of_nonneg_of_nonpos (hu0 _) (hJ _ (by omega))
  have hsplit2 := Summable.sum_add_tsum_nat_add J hu2
  have htail2 : 0 ≤ ∑' i, u (i + J) ^ 2 := tsum_nonneg fun i => sq_nonneg _
  refine ⟨by linarith, by linarith, fun heq k hk => ?_⟩
  have h0 : ∑' i, u (i + J) ^ 2 = 0 := by linarith
  have hs : Summable fun i => u (i + J) ^ 2 := (summable_nat_add_iff J).2 hu2
  have := hs.le_tsum (k - J) fun j _ => sq_nonneg _
  rw [h0, show k - J + J = k by omega] at this
  nlinarith [sq_nonneg (u k)]

-- The squares `(m - k)^2` over the first `J ≥ 1` ages, for `J - 1 < m`, sum to at most
-- `(2m + 1)^3/24`.
private theorem sum_sq_le {m : ℝ} {J : ℕ} (hJ1 : 1 ≤ J) (hm1 : (J : ℝ) - 1 < m) :
    ∑ k ∈ range J, (m - k) ^ 2 ≤ (2 * m + 1) ^ 3 / 24 := by
  have e : ∑ k ∈ range J, (m - k) ^ 2 = J * m ^ 2 - 2 * m * (J * ((J : ℝ) - 1) / 2) +
      J * ((J : ℝ) - 1) * (2 * J - 1) / 6 := by
    rw [sum_congr rfl fun (k : ℕ) _ => show (m - k) ^ 2 = m ^ 2 - 2 * m * k + (k : ℝ) ^ 2 by
        ring, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
      sum_range_cast, sum_range_cast_sq]
  rw [e]
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hr0 : 0 < m - ((J : ℝ) - 1) := by linarith
  have key : (2 * m + 1) ^ 3 / 24 - (J * m ^ 2 - 2 * m * (J * ((J : ℝ) - 1) / 2) +
      J * ((J : ℝ) - 1) * (2 * J - 1) / 6) = (2 * J - 1) / 24 +
        (m - ((J : ℝ) - 1)) * ((m - ((J : ℝ) - 1) - 3 / 4) ^ 2 / 3 + 1 / 16) := by
    ring
  have : 0 ≤ (m - ((J : ℝ) - 1)) * ((m - ((J : ℝ) - 1) - 3 / 4) ^ 2 / 3 + 1 / 16) := by
    positivity
  linarith

/-- **For $n \ge 1$ the linearly decreasing weights $2(n - k)/(n(n + 1))$, $k < n$, are the only
ones with the least $\sum_k w_k^2$ among the weights of mean age at most $(n - 1)/3$, and no weights
of finite mean age $L$ have $\sum_k w_k^2$ below $8/(9(2L + 1))$, where $8/9$ cannot be improved.**
Weights are real numbers $u_0, u_1, u_2, \dots$ with $u_k \ge 0$, $\sum_k u_k = 1$ and
$\sum_k k\,u_k$ convergent, where $u_k$ is the weight of the observation of age $k$; their mean age
is $L = \sum_k k\,u_k$. Then:

1. for $n \ge 1$, the linear weights have sum $1$, mean age $(n - 1)/3$ and sum of squares
   $2(2n + 1)/(3n(n + 1))$;
2. for $n \ge 1$, all weights of mean age at most $(n - 1)/3$ have
   $\sum_k u_k^2 \ge 2(2n + 1)/(3n(n + 1))$, with equality only for the linear weights;
3. all weights have $\sum_k u_k^2 \ge 8/(9(2L + 1))$;
4. for the linear weights, $(2L + 1)\sum_k w_k^2$ tends to $8/9$ as $n \to \infty$.

Source: derived here. -/
theorem linear_weights_best :
    (∀ {n : ℕ}, 1 ≤ n → ∑' k, linearWeights n k = 1 ∧
      meanAge (linearWeights n) = ((n : ℝ) - 1) / 3 ∧
      ∑' k, linearWeights n k ^ 2 = 2 * (2 * n + 1) / (3 * n * (n + 1))) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ {u : ℕ → ℝ}, (∀ k, 0 ≤ u k) → ∑' k, u k = 1 →
      Summable (fun k : ℕ => (k : ℝ) * u k) → meanAge u ≤ ((n : ℝ) - 1) / 3 →
      2 * (2 * n + 1) / (3 * n * (n + 1)) ≤ ∑' k, u k ^ 2 ∧
      (∑' k, u k ^ 2 = 2 * (2 * n + 1) / (3 * n * (n + 1)) → u = linearWeights n)) ∧
    (∀ {u : ℕ → ℝ}, (∀ k, 0 ≤ u k) → ∑' k, u k = 1 → Summable (fun k : ℕ => (k : ℝ) * u k) →
      8 / (9 * (2 * meanAge u + 1)) ≤ ∑' k, u k ^ 2) ∧
    Tendsto (fun n : ℕ => (2 * meanAge (linearWeights n) + 1) * ∑' k, linearWeights n k ^ 2)
      atTop (𝓝 (8 / 9)) := by
  refine ⟨fun {n} hn => linear_sums hn, fun {n} hn {u} hu0 hu1 hL hLn => ?_,
    fun {u} hu0 hu1 hL => ?_, ?_⟩
  · -- the linear weights are the best
    obtain ⟨_, _, s3⟩ := linear_sums hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : 0 ≤ 2 / ((n : ℝ) * (n + 1)) := by positivity
    obtain ⟨hX, hhead, heq⟩ := head_bounds hu0 hu1 hL (a := 2 / ((n : ℝ) + 1))
      (c := 2 / ((n : ℝ) * (n + 1))) (J := n) fun k hk => linear_tail hn hk
    rw [sum_congr rfl fun k hk => show u k * (2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) * (n + 1)) * k) =
      u k * linearWeights n k by rw [linear_eq (mem_range.1 hk)]] at hX
    have hW : ∑ k ∈ range n, linearWeights n k ^ 2 = 2 * (2 * n + 1) / (3 * n * (n + 1)) := by
      rw [← s3, tsum_of_lt]
      intro k hk
      simp [linearWeights, not_lt.2 hk]
    have hW2 : 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) * (n + 1)) * (((n : ℝ) - 1) / 3) =
        2 * (2 * n + 1) / (3 * n * (n + 1)) := by
      field_simp
      ring
    have hexp : ∑ k ∈ range n, u k ^ 2 = ∑ k ∈ range n, (u k - linearWeights n k) ^ 2 +
        2 * ∑ k ∈ range n, u k * linearWeights n k - ∑ k ∈ range n, linearWeights n k ^ 2 := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    have hD : 0 ≤ ∑ k ∈ range n, (u k - linearWeights n k) ^ 2 :=
      sum_nonneg fun k _ => sq_nonneg _
    have hcL := mul_le_mul_of_nonneg_left hLn hc
    refine ⟨by linarith, fun hEq => ?_⟩
    have hD0 : ∑ k ∈ range n, (u k - linearWeights n k) ^ 2 = 0 := by linarith
    have hzero := heq (by linarith)
    have hD0' := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 hD0
    funext k
    by_cases hk : k < n
    · have h := hD0' k (mem_range.2 hk)
      have h' := (pow_eq_zero_iff two_ne_zero).1 h
      linarith
    · rw [hzero k (not_lt.1 hk)]
      simp [linearWeights, hk]
  · -- the factor `8/9`
    have hL0 : 0 ≤ meanAge u := tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg k) (hu0 k)
    set m : ℝ := 3 * meanAge u + 1 with hm
    have hm0 : 1 ≤ m := by linarith
    have hJm : m ≤ ⌈m⌉₊ := Nat.le_ceil m
    have hJm' : ((⌈m⌉₊ : ℕ) : ℝ) - 1 < m := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ m)
      linarith
    have hJ1 : 1 ≤ ⌈m⌉₊ := by
      have : (1 : ℝ) ≤ ⌈m⌉₊ := hm0.trans hJm
      exact_mod_cast this
    obtain ⟨hX, hhead, _⟩ := head_bounds hu0 hu1 hL (a := m) (c := 1) (J := ⌈m⌉₊)
      fun k hk => by
        have : ((⌈m⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
        linarith
    simp only [one_mul] at hX
    have hS := sum_sq_le hJ1 hJm'
    have hA : 0 < 2 * meanAge u + 1 := by linarith
    set A : ℝ := 2 * meanAge u + 1 with hAdef
    set lam : ℝ := 8 / (9 * A ^ 2) with hlamdef
    have hlam : 0 ≤ lam := by positivity
    have hquad : 2 * lam * ∑ k ∈ range ⌈m⌉₊, u k * (m - k) -
        lam ^ 2 * ∑ k ∈ range ⌈m⌉₊, (m - k) ^ 2 ≤ ∑ k ∈ range ⌈m⌉₊, u k ^ 2 := by
      have h := sum_nonneg (s := range ⌈m⌉₊) fun k _ => sq_nonneg (u k - lam * (m - k))
      have e : ∑ k ∈ range ⌈m⌉₊, (u k - lam * (m - k)) ^ 2 = ∑ k ∈ range ⌈m⌉₊, u k ^ 2 -
          2 * lam * ∑ k ∈ range ⌈m⌉₊, u k * (m - k) +
            lam ^ 2 * ∑ k ∈ range ⌈m⌉₊, (m - k) ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by ring
      linarith
    have hmL : m - meanAge u = A := by rw [hm, hAdef]; ring
    have hS' : (2 * m + 1) ^ 3 / 24 = 9 * A ^ 3 / 8 := by rw [hm, hAdef]; ring
    have h1 : 2 * lam * A ≤ 2 * lam * ∑ k ∈ range ⌈m⌉₊, u k * (m - k) := by
      have : A ≤ ∑ k ∈ range ⌈m⌉₊, u k * (m - k) := hmL ▸ hX
      nlinarith
    have h2 : lam ^ 2 * ∑ k ∈ range ⌈m⌉₊, (m - k) ^ 2 ≤ lam ^ 2 * (9 * A ^ 3 / 8) :=
      mul_le_mul_of_nonneg_left (hS.trans hS'.le) (sq_nonneg _)
    have h3 : 2 * lam * A - lam ^ 2 * (9 * A ^ 3 / 8) = 8 / (9 * A) := by
      rw [hlamdef]
      field_simp
      ring
    linarith
  · -- the factor `8/9` cannot be improved
    have hev : ∀ᶠ n : ℕ in atTop, 8 / 9 + 2 / 9 * ((1 / (n : ℝ)) * (1 / ((n : ℝ) + 1))) =
        (2 * meanAge (linearWeights n) + 1) * ∑' k, linearWeights n k ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨_, s2, s3⟩ := linear_sums hn
      rw [s2, s3]
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hlim : Tendsto (fun n : ℕ => 8 / 9 + 2 / 9 * ((1 / (n : ℝ)) * (1 / ((n : ℝ) + 1))))
        atTop (𝓝 (8 / 9)) := by
      have := (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul (2 / 9)).const_add (8 / 9)
      simpa using this
    exact hlim.congr' hev

end MathlibExt.Probability.TimeSeries.WeightsForOldData
