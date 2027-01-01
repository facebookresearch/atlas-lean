/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # How many steps in a return: one or infinitely many, but an intermediate λ can be better

The value `V(s₀)` of the first state of a trajectory is estimated from `n` rewards followed by an
approximate value `V̂(s_n)` (the `n`-step return `G_n = ∑_{t<n} γ^t r_t + γ^n V̂(s_n)`), or from
the mixture of all these returns with the weights `(1 - λ) λ^{n-1}` (the `λ`-return). Write
`ε_t = r_t + γ V(s_{t+1}) - V(s_t)` for the noise of one step and `δ_t = V̂(s_t) - V(s_t) - B` for
the error of the approximate value after a bias `B`, so that
`G_n - V(s₀) = ∑_{t<n} γ^t ε_t + γ^n (B + δ_n)` (`stepError`). The `λ`-return cut after `T + 1`
steps has the error `∑_{n<T} (1 - λ) λ^n (G_{n+1} - V(s₀)) + λ^T (G_{T+1} - V(s₀))`
(`lambdaError`). The noises are square integrable, centered and uncorrelated, of variance `w`;
the value errors are square integrable, centered and uncorrelated, of variance `v`; and the
noises are uncorrelated with the value errors.

* `stepError_eq`: the error of the `n`-step return telescopes into the noises and one value
  error, and the error of the `λ`-return is `∑_{t ≤ T} (γλ)^t ε_t` plus a weighted sum of value
  errors; `λ = 0` gives the one-step return and `λ = 1` the longest one.
* `stepMSE_ge`: for `0 ≤ γ < 1`, `M_n = w (1 - γ^{2n})/(1 - γ²) + γ^{2n} (B² + v)` (`stepMSE`)
  equals `M_∞ + γ^{2n} (B² + v - M_∞)` with `M_∞ = w/(1 - γ²)`, so `M_n` is monotone in `n`: its
  smallest value for `n ≥ 1` is `M_1`, or no value is below the limit `M_∞`; for `0 < γ` and
  `B² + v ≠ M_∞` every `n ≥ 2` is strictly worse than the better of the two. With
  `M(λ) = w/(1 - γ²λ²) + γ² (1 - λ)² (B²/(1 - γλ)² + v/(1 - γ²λ²))` (`lambdaMSE`), `M(0) = M_1` and
  `M(1) = M_∞`.
* `exists_lambda_lt`: if `0 < γ < 1`, `w > 0`, `v ≥ 0` and (`B ≠ 0` or `v > 0`), some `λ` in
  `(0, 1)` has `M(λ) < M_n` for every `n ≥ 1`.
* `integral_sq_stepError`: for `0 ≤ γ < 1` the mean squared error of the `n`-step return is `M_n`,
  so it is monotone in the number of steps: among the `n ≥ 1`, the best number of steps is `1`, or
  more steps are never worse. For `0 ≤ λ ≤ 1` the mean squared error of the `λ`-return tends to
  `M(λ)` as the trajectory grows. If moreover `0 < γ`, `w > 0`, and `B ≠ 0` or `v > 0`, the
  `λ`-return with some `λ` in `(0, 1)` has, in the limit of a long trajectory, a smaller mean
  squared error than every `n`-step return with `n ≥ 1`.

If `E[r_t + γ V(s_{t+1})]` given the history through `s_t` is `V(s_t)`, the one-step noise is a
martingale difference, so the noises are uncorrelated; equal variances, and value errors
uncorrelated with each other and with the noises, are the assumption here.

The mean square of `c + ∑ a_k ε_k + ∑ b_k δ_k` is `c² + w ∑ a_k² + v ∑ b_k²`. For the intermediate
`λ`, the derivative of `M` is `-2γ² (B² (1 - γ) + v) < 0` at `0` and `2wγ²/(1 - γ²)² > 0` at `1`, so
`M` takes values below `M(0)` just after `0` and below `M(1)` just before `1`.

## References

* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, second edition, MIT
  Press, 2018 (not read; unverified): the $n$-step returns and the $\lambda$-returns.
* L. Espeholt, H. Soyer, R. Munos, K. Simonyan, V. Mnih, T. Ward, Y. Doron, V. Firoiu, T. Harley, I.
  Dunning, S. Legg and K. Kavukcuoglu, *IMPALA: Scalable Distributed Deep-RL with Importance
  Weighted Actor-Learner Architectures*, ICML 2018, PMLR 80, Section 4.1, equation (2) (p. 1409)
  (not read; unverified), for the return with $\lambda = 1$.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory

namespace Cslib.MachineLearning.StepReturnError

/-! ### The errors and their mean squares -/

/-- **Error of the n-step return.** For real numbers $\gamma$ and $B$, real functions
$\varepsilon_t$ and $\delta_t$ ($t = 0, 1, \dots$) on a set $\Omega$ and $n \in \mathbb N$, $E_n =
\sum_{t<n} \gamma^t \varepsilon_t + \gamma^n (B + \delta_n)$, with $\gamma^0 = 1$. With the noises
$\varepsilon_t = r_t + \gamma V(s_{t+1}) - V(s_t)$ and the value errors $\delta_t = \hat V(s_t) -
V(s_t) - B$, it is the error of the $n$-step return $\sum_{t<n} \gamma^t r_t + \gamma^n \hat V(s_n)$
as an estimate of $V(s_0)$.

Source: introduced here. -/
noncomputable def stepError {Ω : Type*} (γ B : ℝ) (ε δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ range n, γ ^ t * ε t ω + γ ^ n * (B + δ n ω)

/-- **Error of the λ-return cut after T + 1 steps.** For real numbers $\gamma$, $\lambda$ and $B$,
real functions $\varepsilon_t$ and $\delta_t$ on a set $\Omega$ and $T \in \mathbb N$,
$E^\lambda_T = \sum_{n<T} (1 - \lambda) \lambda^n E_{n+1} + \lambda^T E_{T+1}$, where $E_n =
\sum_{t<n} \gamma^t \varepsilon_t + \gamma^n (B + \delta_n)$ is the error of the $n$-step return.

Source: introduced here. -/
noncomputable def lambdaError {Ω : Type*} (γ l B : ℝ) (ε δ : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ range T, (1 - l) * l ^ n * stepError γ B ε δ (n + 1) ω +
    l ^ T * stepError γ B ε δ (T + 1) ω

/-- **Mean squared error formula of the n-step return.** For real numbers $\gamma$, $w$, $v$, $B$
and $n \in \mathbb N$, $M_n = w (1 - \gamma^{2n})/(1 - \gamma^2) + \gamma^{2n} (B^2 + v)$, with
$x/0 = 0$ and $\gamma^0 = 1$.

Source: introduced here. -/
noncomputable def stepMSE (γ w v B : ℝ) (n : ℕ) : ℝ :=
  w * (1 - γ ^ (2 * n)) / (1 - γ ^ 2) + γ ^ (2 * n) * (B ^ 2 + v)

/-- **Mean squared error formula of the λ-return.** For real numbers $\gamma$, $\lambda$, $w$, $v$
and $B$, $M(\lambda) = w/(1 - \gamma^2\lambda^2) + \gamma^2 (1 - \lambda)^2 \bigl(B^2/(1 -
\gamma\lambda)^2 + v/(1 - \gamma^2\lambda^2)\bigr)$, with $x/0 = 0$.

Source: introduced here. -/
noncomputable def lambdaMSE (γ l w v B : ℝ) : ℝ :=
  w / (1 - γ ^ 2 * l ^ 2) +
    γ ^ 2 * (1 - l) ^ 2 * (B ^ 2 / (1 - γ * l) ^ 2 + v / (1 - γ ^ 2 * l ^ 2))

/-! ### Identities -/

/-- **The errors of the n-step return and of the λ-return in terms of the noises and the value
errors.** Let $\gamma$ and $B$ be real numbers and $\varepsilon_t$, $\delta_t$ (for
$t = 0, 1, \dots$) real functions on a set $\Omega$, and let
$E_n = \sum_{t<n} \gamma^t \varepsilon_t + \gamma^n (B + \delta_n)$, with $\gamma^0 = 1$, and
$E^\lambda_T = \sum_{n<T} (1 - \lambda) \lambda^n E_{n+1} + \lambda^T E_{T+1}$.

1. If $\varepsilon_t = r_t + \gamma V_{t+1} - V_t$ and $\delta_t = \hat V_t - V_t - B$ for functions
   $r_t$, $V_t$ and $\hat V_t$, then $\sum_{t<n} \gamma^t r_t + \gamma^n \hat V_n - V_0 = E_n$ for
   every $n$.
2. For every $\lambda$ and $T$, with $c_n = (1 - \lambda)\lambda^n\gamma^{n+1}$ for $n < T$ and
   $c_T = \lambda^T\gamma^{T+1}$:
   $E^\lambda_T = \sum_{t \le T} (\gamma\lambda)^t \varepsilon_t +
   \sum_{n \le T} c_n (B + \delta_{n+1})$.
3. For $\lambda = 0$, $E^\lambda_T = E_1$, and for $\lambda = 1$, $E^\lambda_T = E_{T+1}$, for every
   $T$.

Source: derived here, except that for $n \ge 1$ item 1 also follows from the forward view of the
λ-return with $\lambda = 1$ at the time $0$, for the value function equal to $V_t$ at the times $t <
n$ and to $\hat V_n$ at the time $n$, where the λ-return is the return to the end of the trajectory
(not formalized): L. Espeholt, H. Soyer, R. Munos, K. Simonyan, V. Mnih, T. Ward, Y. Doron, V.
Firoiu, T. Harley, I. Dunning, S. Legg and K. Kavukcuoglu, *IMPALA: Scalable Distributed Deep-RL
with Importance Weighted Actor-Learner Architectures*, ICML 2018, PMLR 80, Section 4.1, equation (2)
(p. 1409) (not read; unverified). The $n$-step returns and the $\lambda$-returns, with examples in
which an intermediate number of steps or an intermediate $\lambda$ learns best, are in R. S. Sutton
and A. G. Barto, *Reinforcement Learning: An Introduction*, second edition, MIT Press, 2018 (not
read; unverified). -/
theorem stepError_eq {Ω : Type*} (γ B : ℝ) (ε δ : ℕ → Ω → ℝ) :
    (∀ r V Vh : ℕ → Ω → ℝ, (∀ t ω, ε t ω = r t ω + γ * V (t + 1) ω - V t ω) →
      (∀ t ω, δ t ω = Vh t ω - V t ω - B) → ∀ n ω,
        ∑ t ∈ range n, γ ^ t * r t ω + γ ^ n * Vh n ω - V 0 ω = stepError γ B ε δ n ω) ∧
    (∀ l T ω, lambdaError γ l B ε δ T ω =
      ∑ t ∈ range (T + 1), (γ * l) ^ t * ε t ω +
        ∑ n ∈ range T, (1 - l) * l ^ n * γ ^ (n + 1) * (B + δ (n + 1) ω) +
          l ^ T * γ ^ (T + 1) * (B + δ (T + 1) ω)) ∧
    (∀ T ω, lambdaError γ 0 B ε δ T ω = stepError γ B ε δ 1 ω) ∧
    (∀ T ω, lambdaError γ 1 B ε δ T ω = stepError γ B ε δ (T + 1) ω) := by
  refine ⟨fun r V Vh hε hδ n ω ↦ ?_, fun l T ω ↦ ?_, fun T ω ↦ ?_, fun T ω ↦ ?_⟩
  · -- Telescoping.
    induction n with
    | zero => simp [stepError, hδ]
    | succ n ih =>
      have e1 : stepError γ B ε δ (n + 1) ω = stepError γ B ε δ n ω + γ ^ n * ε n ω +
          γ ^ (n + 1) * (B + δ (n + 1) ω) - γ ^ n * (B + δ n ω) := by
        simp only [stepError, sum_range_succ]; ring
      rw [e1, ← ih, sum_range_succ, hε, hδ, hδ]
      ring
  · induction T with
    | zero => simp [lambdaError, stepError]
    | succ T ih =>
      have e1 : lambdaError γ l B ε δ (T + 1) ω = lambdaError γ l B ε δ T ω +
          l ^ (T + 1) * (stepError γ B ε δ (T + 2) ω - stepError γ B ε δ (T + 1) ω) := by
        simp only [lambdaError, sum_range_succ]; ring
      have e2 : stepError γ B ε δ (T + 2) ω - stepError γ B ε δ (T + 1) ω =
          γ ^ (T + 1) * ε (T + 1) ω + γ ^ (T + 2) * (B + δ (T + 2) ω) -
            γ ^ (T + 1) * (B + δ (T + 1) ω) := by
        simp only [stepError, sum_range_succ]; ring
      rw [e1, ih, e2, sum_range_succ (fun t ↦ (γ * l) ^ t * ε t ω) (T + 1),
        sum_range_succ (fun n ↦ (1 - l) * l ^ n * γ ^ (n + 1) * (B + δ (n + 1) ω)) T]
      ring
  · rcases Nat.eq_zero_or_pos T with h | h
    · subst h; simp [lambdaError]
    · obtain ⟨T, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
      simp [lambdaError, sum_range_succ']
  · simp [lambdaError]

/-! ### Mean squares of linear combinations -/

section MeanSquare

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

-- The integral of the product of two finite linear combinations.
private theorem integral_sum_mul_sum {Z Z' : ℕ → Ω → ℝ} (hZ : ∀ k, MemLp (Z k) 2 μ)
    (hZ' : ∀ k, MemLp (Z' k) 2 μ) (s u : Finset ℕ) (a b : ℕ → ℝ) :
    ∫ ω, (∑ k ∈ s, a k * Z k ω) * (∑ j ∈ u, b j * Z' j ω) ∂μ =
      ∑ k ∈ s, ∑ j ∈ u, a k * b j * ∫ ω, Z k ω * Z' j ω ∂μ := by
  have hint : ∀ k j, Integrable (fun ω ↦ a k * b j * (Z k ω * Z' j ω)) μ :=
    fun k j ↦ ((hZ k).integrable_mul (hZ' j)).const_mul _
  simp only [sum_mul_sum]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ ?_]
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ ?_]
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [← integral_const_mul]
      congr 1; funext ω; ring
    · exact (hint k j).congr (Eventually.of_forall fun ω ↦ by simp only; ring)
  · exact (hint k j).congr (Eventually.of_forall fun ω ↦ by simp only; ring)

-- The mean square of `c + ∑ a_k ε_k + ∑ b_k δ_k` for centered, uncorrelated noises of variances
-- `w` and `v`.
private theorem integral_sq_lin [IsProbabilityMeasure μ] {ε δ : ℕ → Ω → ℝ} {w v : ℝ}
    (hε : ∀ t, MemLp (ε t) 2 μ) (hδ : ∀ t, MemLp (δ t) 2 μ)
    (hε0 : ∀ t, ∫ ω, ε t ω ∂μ = 0) (hδ0 : ∀ t, ∫ ω, δ t ω ∂μ = 0)
    (hεε : ∀ s t, ∫ ω, ε s ω * ε t ω ∂μ = if s = t then w else 0)
    (hδδ : ∀ s t, ∫ ω, δ s ω * δ t ω ∂μ = if s = t then v else 0)
    (hεδ : ∀ s t, ∫ ω, ε s ω * δ t ω ∂μ = 0) (c : ℝ) (s u : Finset ℕ) (a b : ℕ → ℝ) :
    ∫ ω, (c + ∑ k ∈ s, a k * ε k ω + ∑ k ∈ u, b k * δ k ω) ^ 2 ∂μ =
      c ^ 2 + w * ∑ k ∈ s, a k ^ 2 + v * ∑ k ∈ u, b k ^ 2 := by
  set X : Ω → ℝ := fun ω ↦ ∑ k ∈ s, a k * ε k ω
  set Y : Ω → ℝ := fun ω ↦ ∑ k ∈ u, b k * δ k ω
  have hX : Integrable X μ :=
    integrable_finsetSum _ fun k _ ↦ ((hε k).integrable one_le_two).const_mul _
  have hY : Integrable Y μ :=
    integrable_finsetSum _ fun k _ ↦ ((hδ k).integrable one_le_two).const_mul _
  have hXL : MemLp X 2 μ := memLp_finsetSum _ fun k _ ↦ (hε k).const_mul _
  have hYL : MemLp Y 2 μ := memLp_finsetSum _ fun k _ ↦ (hδ k).const_mul _
  have hX0 : ∫ ω, X ω ∂μ = 0 := by
    simp only [X]
    rw [integral_finsetSum _ fun k _ ↦ ((hε k).integrable one_le_two).const_mul _]
    simp [integral_const_mul, hε0]
  have hY0 : ∫ ω, Y ω ∂μ = 0 := by
    simp only [Y]
    rw [integral_finsetSum _ fun k _ ↦ ((hδ k).integrable one_le_two).const_mul _]
    simp [integral_const_mul, hδ0]
  have hXX : ∫ ω, X ω * X ω ∂μ = w * ∑ k ∈ s, a k ^ 2 := by
    simp only [X]
    rw [integral_sum_mul_sum hε hε, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [hεε, mul_ite, mul_zero]
    rw [sum_ite_eq s k]
    simp only [hk, ↓reduceIte]
    ring
  have hYY : ∫ ω, Y ω * Y ω ∂μ = v * ∑ k ∈ u, b k ^ 2 := by
    simp only [Y]
    rw [integral_sum_mul_sum hδ hδ, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [hδδ, mul_ite, mul_zero]
    rw [sum_ite_eq u k]
    simp only [hk, ↓reduceIte]
    ring
  have hXY : ∫ ω, X ω * Y ω ∂μ = 0 := by
    simp only [X, Y]
    rw [integral_sum_mul_sum hε hδ]
    simp [hεδ]
  have e : ∀ ω, (c + X ω + Y ω) ^ 2 =
      c ^ 2 + (2 * c * X ω + (2 * c * Y ω + (X ω * X ω + (2 * (X ω * Y ω) + Y ω * Y ω)))) :=
    fun ω ↦ by ring
  have iXX : Integrable (fun ω ↦ X ω * X ω) μ := hXL.integrable_mul hXL
  have iYY : Integrable (fun ω ↦ Y ω * Y ω) μ := hYL.integrable_mul hYL
  have iXY : Integrable (fun ω ↦ X ω * Y ω) μ := hXL.integrable_mul hYL
  change ∫ ω, (c + X ω + Y ω) ^ 2 ∂μ = _
  simp only [e]
  have i5 : Integrable (fun ω ↦ 2 * (X ω * Y ω) + Y ω * Y ω) μ := (iXY.const_mul 2).add iYY
  have i4 : Integrable (fun ω ↦ X ω * X ω + (2 * (X ω * Y ω) + Y ω * Y ω)) μ := iXX.add i5
  have i3 : Integrable (fun ω ↦ 2 * c * Y ω + (X ω * X ω + (2 * (X ω * Y ω) + Y ω * Y ω))) μ :=
    (hY.const_mul _).add i4
  have i2 : Integrable (fun ω ↦ 2 * c * X ω + (2 * c * Y ω + (X ω * X ω +
      (2 * (X ω * Y ω) + Y ω * Y ω)))) μ := (hX.const_mul _).add i3
  rw [integral_add (integrable_const (c ^ 2)) i2, integral_add (hX.const_mul (2 * c)) i3,
    integral_add (hY.const_mul (2 * c)) i4, integral_add iXX i5,
    integral_add (iXY.const_mul 2) iYY, integral_const_mul, integral_const_mul,
    integral_const_mul, hX0, hY0, hXX, hXY, hYY]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero, zero_add]
  ring

end MeanSquare


/-! ### Comparisons -/

/-- **The mean squared error formula of the n-step return is monotone in the number of steps.** Let
$0 \le \gamma < 1$ and $w$, $v$, $B$ be real, with $\gamma^0 = 1$, also for $\gamma = 0$. Let
$M_n = w (1 - \gamma^{2n})/(1 - \gamma^2) + \gamma^{2n} (B^2 + v)$, $M_\infty = w/(1 - \gamma^2)$
and $M(\lambda) = w/(1 - \gamma^2\lambda^2) + \gamma^2 (1 - \lambda)^2 R(\lambda)$ with
$R(\lambda) = B^2/(1 - \gamma\lambda)^2 + v/(1 - \gamma^2\lambda^2)$.

1. $M_n = M_\infty + \gamma^{2n} (B^2 + v - M_\infty)$ for every $n$.
2. If $B^2 + v \le M_\infty$, then $M_n$ is nondecreasing in $n$.
3. If $M_\infty \le B^2 + v$, then $M_n$ is nonincreasing in $n$.
4. $\min(M_1, M_\infty) \le M_n$ for every $n \ge 1$.
5. If $\gamma > 0$ and $B^2 + v \ne M_\infty$, then $\min(M_1, M_\infty) < M_n$ for every $n \ge 2$.
6. $M(0) = M_1$ and $M(1) = M_\infty$.

So $M_n$ is monotone in $n$: its smallest value for $n \ge 1$ is $M_1$, or no value is below the
limit $M_\infty$.

Source: derived here. The $n$-step returns and the $\lambda$-returns, with examples in which an
intermediate number of steps or an intermediate $\lambda$ learns best, are in R. S. Sutton and A. G.
Barto, *Reinforcement Learning: An Introduction*, second edition, MIT Press, 2018 (not read;
unverified). -/
theorem stepMSE_ge {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (w v B : ℝ) :
    (∀ n, stepMSE γ w v B n = w / (1 - γ ^ 2) + γ ^ (2 * n) * (B ^ 2 + v - w / (1 - γ ^ 2))) ∧
    (B ^ 2 + v ≤ w / (1 - γ ^ 2) → Monotone (stepMSE γ w v B)) ∧
    (w / (1 - γ ^ 2) ≤ B ^ 2 + v → Antitone (stepMSE γ w v B)) ∧
    (∀ n, 1 ≤ n → min (stepMSE γ w v B 1) (w / (1 - γ ^ 2)) ≤ stepMSE γ w v B n) ∧
    (0 < γ → B ^ 2 + v ≠ w / (1 - γ ^ 2) → ∀ n, 2 ≤ n →
      min (stepMSE γ w v B 1) (w / (1 - γ ^ 2)) < stepMSE γ w v B n) ∧
    lambdaMSE γ 0 w v B = stepMSE γ w v B 1 ∧ lambdaMSE γ 1 w v B = w / (1 - γ ^ 2) := by
  have hγ2 : γ ^ 2 < 1 := by nlinarith
  have hne : (1 : ℝ) - γ ^ 2 ≠ 0 := by linarith
  set M := w / (1 - γ ^ 2)
  set D := B ^ 2 + v - M
  have hform : ∀ n, stepMSE γ w v B n = M + γ ^ (2 * n) * D := by
    intro n
    simp only [stepMSE, M, D]
    field_simp
    ring
  -- `γ^{2n}` is nonnegative and does not increase with `n`.
  have hg0 : ∀ n, 0 ≤ γ ^ (2 * n) := fun n ↦ pow_nonneg hγ0 _
  have hganti : ∀ m n, m ≤ n → γ ^ (2 * n) ≤ γ ^ (2 * m) := by
    intro m n hmn
    rw [pow_mul, pow_mul]
    exact pow_le_pow_of_le_one (sq_nonneg γ) hγ2.le hmn
  have hmono : D ≤ 0 → Monotone (stepMSE γ w v B) := fun hD m n hmn ↦ by
    rw [hform, hform]; nlinarith [hganti m n hmn]
  have hanti : 0 ≤ D → Antitone (stepMSE γ w v B) := fun hD m n hmn ↦ by
    rw [hform, hform]; nlinarith [hganti m n hmn]
  refine ⟨hform, fun h ↦ hmono (by simp only [D]; linarith),
    fun h ↦ hanti (by simp only [D]; linarith), fun n hn ↦ ?_, fun hγ hD n hn ↦ ?_, ?_, ?_⟩
  · rcases le_total D 0 with hD | hD
    · exact (min_le_left _ _).trans (hmono hD hn)
    · refine (min_le_right _ _).trans ?_
      rw [hform]; nlinarith [hg0 n]
  · have hD' : D ≠ 0 := fun h ↦ hD (by simp only [D] at h; linarith)
    rcases lt_or_gt_of_ne hD' with hD | hD
    · -- The error increases strictly from one step.
      refine (min_le_left _ _).trans_lt ?_
      rw [hform, hform]
      have hlt : γ ^ (2 * n) < γ ^ (2 * 1) := by
        rw [pow_mul, pow_mul]
        exact pow_lt_pow_right_of_lt_one₀ (by positivity) hγ2 (by omega)
      nlinarith
    · refine (min_le_right _ _).trans_lt ?_
      rw [hform]
      have : 0 < γ ^ (2 * n) := pow_pos hγ _
      nlinarith
  · simp only [lambdaMSE, stepMSE]
    field_simp
    ring
  · simp [lambdaMSE, M]

/-! ### An intermediate λ -/

-- The derivative of the limit mean squared error of the `λ`-return.
private theorem hasDerivAt_lambdaMSE (γ w v B : ℝ) {x : ℝ} (h1 : 1 - γ * x ≠ 0)
    (h2 : 1 - γ ^ 2 * x ^ 2 ≠ 0) :
    HasDerivAt (fun l ↦ lambdaMSE γ l w v B)
      ((0 * (1 - γ ^ 2 * x ^ 2) - w * -(γ ^ 2 * (2 * x))) / (1 - γ ^ 2 * x ^ 2) ^ 2 +
        (γ ^ 2 * (2 * (1 - x) * -1) * (B ^ 2 / (1 - γ * x) ^ 2 + v / (1 - γ ^ 2 * x ^ 2)) +
          γ ^ 2 * (1 - x) ^ 2 *
            ((0 * (1 - γ * x) ^ 2 - B ^ 2 * (2 * (1 - γ * x) * -γ)) / ((1 - γ * x) ^ 2) ^ 2 +
              (0 * (1 - γ ^ 2 * x ^ 2) - v * -(γ ^ 2 * (2 * x))) /
                (1 - γ ^ 2 * x ^ 2) ^ 2))) x := by
  have hp : HasDerivAt (fun l : ℝ ↦ 1 - γ ^ 2 * l ^ 2) (-(γ ^ 2 * (2 * x))) x := by
    have := ((hasDerivAt_pow 2 x).const_mul (γ ^ 2)).const_sub 1
    exact this.congr_deriv (by push_cast; ring)
  have hq : HasDerivAt (fun l : ℝ ↦ (1 - γ * l) ^ 2) (2 * (1 - γ * x) * -γ) x := by
    have := (((hasDerivAt_id x).const_mul γ).const_sub 1).pow 2
    exact this.congr_deriv (by simp only [id]; push_cast; ring)
  have hs : HasDerivAt (fun l : ℝ ↦ (1 - l) ^ 2) (2 * (1 - x) * -1) x := by
    have := ((hasDerivAt_id x).const_sub 1).pow 2
    exact this.congr_deriv (by simp only [id]; push_cast; ring)
  have hq0 : (1 - γ * x) ^ 2 ≠ 0 := pow_ne_zero 2 h1
  have h := ((hasDerivAt_const x w).div hp h2).add
    (((hs.const_mul (γ ^ 2)).mul (((hasDerivAt_const x (B ^ 2)).div hq hq0).add
      ((hasDerivAt_const x v).div hp h2))))
  convert h using 1
  funext l
  simp only [lambdaMSE, Pi.add_apply, Pi.mul_apply, Pi.div_apply]

/-- **Some λ strictly between 0 and 1 beats every positive number of steps in the mean squared
error formulas.** Let $0 < \gamma < 1$, $w > 0$, $v \ge 0$ and $B$ be real, with $B \ne 0$ or
$v > 0$. Let $M_n = w (1 - \gamma^{2n})/(1 - \gamma^2) + \gamma^{2n} (B^2 + v)$ and
$M(\lambda) = w/(1 - \gamma^2\lambda^2) + \gamma^2 (1 - \lambda)^2 R(\lambda)$ with
$R(\lambda) = B^2/(1 - \gamma\lambda)^2 + v/(1 - \gamma^2\lambda^2)$. Then there is $\lambda$ with
$0 < \lambda < 1$ and $M(\lambda) < M_n$ for every $n \ge 1$.

Source: derived here. The $n$-step returns and the $\lambda$-returns, with examples in which an
intermediate number of steps or an intermediate $\lambda$ learns best, are in R. S. Sutton and A. G.
Barto, *Reinforcement Learning: An Introduction*, second edition, MIT Press, 2018 (not read;
unverified). -/
theorem exists_lambda_lt {γ w v B : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hw : 0 < w) (hv : 0 ≤ v)
    (hBv : B ≠ 0 ∨ 0 < v) :
    ∃ l ∈ Set.Ioo (0 : ℝ) 1, ∀ n, 1 ≤ n → lambdaMSE γ l w v B < stepMSE γ w v B n := by
  have hγ2 : γ ^ 2 < 1 := by nlinarith
  set f := fun l ↦ lambdaMSE γ l w v B with hf
  obtain ⟨-, -, -, hmin, -, h0, h1⟩ := stepMSE_ge hγ0.le hγ1 w v B
  -- The slope at `0` is negative.
  have hc : 0 < B ^ 2 * (1 - γ) + v := by
    rcases hBv with hB | hv'
    · have : 0 < B ^ 2 := by positivity
      nlinarith
    · nlinarith [sq_nonneg B]
  have hd0 := hasDerivAt_lambdaMSE γ w v B (x := 0) (by simp) (by simp)
  have hd1 := hasDerivAt_lambdaMSE γ w v B (x := 1) (by simp; linarith) (by simp; nlinarith)
  set D0 := ((0 * (1 - γ ^ 2 * 0 ^ 2) - w * -(γ ^ 2 * (2 * 0))) / (1 - γ ^ 2 * 0 ^ 2) ^ 2 +
        (γ ^ 2 * (2 * (1 - 0) * -1) * (B ^ 2 / (1 - γ * 0) ^ 2 + v / (1 - γ ^ 2 * 0 ^ 2)) +
          γ ^ 2 * (1 - 0) ^ 2 *
            ((0 * (1 - γ * 0) ^ 2 - B ^ 2 * (2 * (1 - γ * 0) * -γ)) / ((1 - γ * 0) ^ 2) ^ 2 +
              (0 * (1 - γ ^ 2 * 0 ^ 2) - v * -(γ ^ 2 * (2 * 0))) / (1 - γ ^ 2 * 0 ^ 2) ^ 2)))
    with hD0
  have hD0neg : D0 < 0 := by
    have : D0 = -2 * γ ^ 2 * (B ^ 2 * (1 - γ) + v) := by simp only [hD0]; ring
    rw [this]
    have : 0 < γ ^ 2 := by positivity
    nlinarith
  set D1 := ((0 * (1 - γ ^ 2 * 1 ^ 2) - w * -(γ ^ 2 * (2 * 1))) / (1 - γ ^ 2 * 1 ^ 2) ^ 2 +
        (γ ^ 2 * (2 * (1 - 1) * -1) * (B ^ 2 / (1 - γ * 1) ^ 2 + v / (1 - γ ^ 2 * 1 ^ 2)) +
          γ ^ 2 * (1 - 1) ^ 2 *
            ((0 * (1 - γ * 1) ^ 2 - B ^ 2 * (2 * (1 - γ * 1) * -γ)) / ((1 - γ * 1) ^ 2) ^ 2 +
              (0 * (1 - γ ^ 2 * 1 ^ 2) - v * -(γ ^ 2 * (2 * 1))) / (1 - γ ^ 2 * 1 ^ 2) ^ 2)))
    with hD1
  have hD1pos : 0 < D1 := by
    have : D1 = 2 * w * γ ^ 2 / (1 - γ ^ 2) ^ 2 := by simp only [hD1]; ring
    rw [this]
    have : 0 < 1 - γ ^ 2 := by linarith
    positivity
  -- A point just above `0` and a point just below `1` improve on the ends.
  have hnear0 : ∃ l ∈ Set.Ioo (0 : ℝ) 1, f l < f 0 := by
    have ht := hd0.tendsto_slope_zero_right
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (f (0 + t) - f 0) < 0 ∧ t < 1 ∧ 0 < t :=
      (ht.eventually (gt_mem_nhds hD0neg)).and
        ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos)).and
          self_mem_nhdsWithin)
    obtain ⟨t, hs, ht1, ht0⟩ := hev.exists
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    rw [smul_eq_mul, zero_add] at hs
    by_contra hge
    push Not at hge
    have := mul_nonneg (inv_pos.2 ht0).le (sub_nonneg.2 hge)
    linarith
  have hnear1 : ∃ l ∈ Set.Ioo (0 : ℝ) 1, f l < f 1 := by
    have ht := hd1.tendsto_slope_zero_left
    have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < t⁻¹ • (f (1 + t) - f 1) ∧ -1 < t ∧ t < 0 :=
      (ht.eventually (lt_mem_nhds hD1pos)).and
        ((eventually_nhdsWithin_of_eventually_nhds
          (eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0))).and self_mem_nhdsWithin)
    obtain ⟨t, hs, ht1, ht0⟩ := hev.exists
    refine ⟨1 + t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [smul_eq_mul] at hs
    have hti : t⁻¹ < 0 := inv_lt_zero.2 ht0
    by_contra hge
    push Not at hge
    have := mul_nonpos_of_nonpos_of_nonneg hti.le (sub_nonneg.2 hge)
    linarith
  -- Start from the better end.
  rcases le_total (stepMSE γ w v B 1) (w / (1 - γ ^ 2)) with hle | hle
  · obtain ⟨l, hl, hlt⟩ := hnear0
    refine ⟨l, hl, fun n hn ↦ ?_⟩
    have : f 0 = min (stepMSE γ w v B 1) (w / (1 - γ ^ 2)) := by
      simp only [hf, h0, min_eq_left hle]
    exact lt_of_lt_of_le (this ▸ hlt) (hmin n hn)
  · obtain ⟨l, hl, hlt⟩ := hnear1
    refine ⟨l, hl, fun n hn ↦ ?_⟩
    have : f 1 = min (stepMSE γ w v B 1) (w / (1 - γ ^ 2)) := by
      simp only [hf, h1, min_eq_right hle]
    exact lt_of_lt_of_le (this ▸ hlt) (hmin n hn)

/-! ### The mean squared errors -/

section Errors

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ε δ : ℕ → Ω → ℝ} {w v : ℝ}

-- The mean square of the `λ`-return error after `T + 1` steps, as three explicit sums.
private theorem integral_sq_lambdaError (hε : ∀ t, MemLp (ε t) 2 μ)
    (hδ : ∀ t, MemLp (δ t) 2 μ) (hε0 : ∀ t, ∫ ω, ε t ω ∂μ = 0)
    (hδ0 : ∀ t, ∫ ω, δ t ω ∂μ = 0)
    (hεε : ∀ s t, ∫ ω, ε s ω * ε t ω ∂μ = if s = t then w else 0)
    (hδδ : ∀ s t, ∫ ω, δ s ω * δ t ω ∂μ = if s = t then v else 0)
    (hεδ : ∀ s t, ∫ ω, ε s ω * δ t ω ∂μ = 0) (γ l B : ℝ) (T : ℕ) :
    ∫ ω, lambdaError γ l B ε δ T ω ^ 2 ∂μ =
      (B * (∑ n ∈ range T, (1 - l) * l ^ n * γ ^ (n + 1) + l ^ T * γ ^ (T + 1))) ^ 2 +
        w * ∑ t ∈ range (T + 1), ((γ * l) ^ t) ^ 2 +
        v * (∑ n ∈ range T, ((1 - l) * l ^ n * γ ^ (n + 1)) ^ 2 + (l ^ T * γ ^ (T + 1)) ^ 2) := by
  -- The shifted errors `δ (k + 1)` satisfy the same hypotheses.
  set δ' : ℕ → Ω → ℝ := fun k ↦ δ (k + 1)
  set b : ℕ → ℝ := fun k ↦ if k < T then (1 - l) * l ^ k * γ ^ (k + 1) else l ^ T * γ ^ (T + 1)
  have hb : ∀ (g : ℕ → ℝ), ∑ k ∈ range (T + 1), b k * g k =
      ∑ n ∈ range T, (1 - l) * l ^ n * γ ^ (n + 1) * g n + l ^ T * γ ^ (T + 1) * g T := by
    intro g
    rw [sum_range_succ]
    simp only [b, lt_irrefl, ↓reduceIte]
    congr 1
    exact sum_congr rfl fun k hk ↦ by simp only [mem_range.1 hk, ↓reduceIte]
  have hform : ∀ ω, lambdaError γ l B ε δ T ω =
      B * (∑ n ∈ range T, (1 - l) * l ^ n * γ ^ (n + 1) + l ^ T * γ ^ (T + 1)) +
        ∑ t ∈ range (T + 1), (γ * l) ^ t * ε t ω + ∑ k ∈ range (T + 1), b k * δ' k ω := by
    intro ω
    rw [(stepError_eq γ B ε δ).2.1 l T ω, hb (fun k ↦ δ' k ω)]
    simp only [δ', mul_add, sum_add_distrib, mul_sum]
    ring_nf
  simp only [hform]
  rw [integral_sq_lin (v := v) hε (fun k ↦ hδ (k + 1)) hε0 (fun k ↦ hδ0 (k + 1)) hεε
    (fun s t ↦ by rw [hδδ]; simp) (fun s t ↦ hεδ s (t + 1))]
  congr 2
  rw [sum_range_succ]
  simp only [b, lt_irrefl, ↓reduceIte]
  congr 1
  exact sum_congr rfl fun k hk ↦ by simp only [mem_range.1 hk, ↓reduceIte]

/-- **The mean squared errors of the n-step returns and of the λ-returns.** Let $\mu$ be a
probability measure on $\Omega$, and let $\varepsilon_t$ and $\delta_t$, for $t = 0, 1, \dots$, be
square integrable functions with $\int \varepsilon_t \, d\mu = 0$, $\int \delta_t \, d\mu = 0$,
$\int \varepsilon_s \varepsilon_t \, d\mu = w$ if $s = t$ and $0$ otherwise,
$\int \delta_s \delta_t \, d\mu = v$ if $s = t$ and $0$ otherwise, and
$\int \varepsilon_s \delta_t \, d\mu = 0$ for all $s$ and $t$. Let $0 \le \gamma < 1$ and $B$ be
real, with $\gamma^0 = 1$, also for $\gamma = 0$. Let
$E_n = \sum_{t<n} \gamma^t \varepsilon_t + \gamma^n (B + \delta_n)$ be the error of the $n$-step
return and $E^\lambda_T = \sum_{n<T} (1 - \lambda) \lambda^n E_{n+1} + \lambda^T E_{T+1}$ that of
the $\lambda$-return cut after $T + 1$ steps.

1. For every $n$: $\int E_n^2 \, d\mu = w (1 - \gamma^{2n})/(1 - \gamma^2) + \gamma^{2n} (B^2 + v)$.
2. The mean squared error $\int E_n^2 \, d\mu$ is nondecreasing in $n$ or nonincreasing in $n$:
   among the $n \ge 1$, the best number of steps is $1$, or more steps are never worse.
3. For every $0 \le \lambda \le 1$, as $T \to \infty$, $\int (E^\lambda_T)^2 \, d\mu$ tends to
   $w/(1 - \gamma^2\lambda^2) + \gamma^2 (1 - \lambda)^2 R(\lambda)$, where
   $R(\lambda) = B^2/(1 - \gamma\lambda)^2 + v/(1 - \gamma^2\lambda^2)$.
4. If moreover $\gamma > 0$, $w > 0$, and $B \ne 0$ or $v > 0$, there is $\lambda$ with
   $0 < \lambda < 1$ such that the limit in item 3 is smaller than $\int E_n^2 \, d\mu$ for every
   $n \ge 1$: in the limit of a long trajectory, the $\lambda$-return with this $\lambda$ has a
   smaller mean squared error than every $n$-step return with $n \ge 1$.

Source: derived here. The $n$-step returns and the $\lambda$-returns, with examples in which an
intermediate number of steps or an intermediate $\lambda$ learns best, are in R. S. Sutton and A. G.
Barto, *Reinforcement Learning: An Introduction*, second edition, MIT Press, 2018 (not read;
unverified). -/
theorem integral_sq_stepError (hε : ∀ t, MemLp (ε t) 2 μ)
    (hδ : ∀ t, MemLp (δ t) 2 μ) (hε0 : ∀ t, ∫ ω, ε t ω ∂μ = 0)
    (hδ0 : ∀ t, ∫ ω, δ t ω ∂μ = 0)
    (hεε : ∀ s t, ∫ ω, ε s ω * ε t ω ∂μ = if s = t then w else 0)
    (hδδ : ∀ s t, ∫ ω, δ s ω * δ t ω ∂μ = if s = t then v else 0)
    (hεδ : ∀ s t, ∫ ω, ε s ω * δ t ω ∂μ = 0) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (B : ℝ) :
    (∀ n, ∫ ω, stepError γ B ε δ n ω ^ 2 ∂μ = stepMSE γ w v B n) ∧
    (Monotone (fun n ↦ ∫ ω, stepError γ B ε δ n ω ^ 2 ∂μ) ∨
      Antitone (fun n ↦ ∫ ω, stepError γ B ε δ n ω ^ 2 ∂μ)) ∧
    (∀ l : ℝ, 0 ≤ l → l ≤ 1 →
      Tendsto (fun T ↦ ∫ ω, lambdaError γ l B ε δ T ω ^ 2 ∂μ) atTop
        (𝓝 (lambdaMSE γ l w v B))) ∧
    (0 < γ → 0 < w → (B ≠ 0 ∨ 0 < v) → ∃ l ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun T ↦ ∫ ω, lambdaError γ l B ε δ T ω ^ 2 ∂μ) atTop
        (𝓝 (lambdaMSE γ l w v B)) ∧
      ∀ n, 1 ≤ n → lambdaMSE γ l w v B < ∫ ω, stepError γ B ε δ n ω ^ 2 ∂μ) := by
  have hγ2 : γ ^ 2 < 1 := by nlinarith
  suffices h12 : (∀ n, ∫ ω, stepError γ B ε δ n ω ^ 2 ∂μ = stepMSE γ w v B n) ∧
      ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
        Tendsto (fun T ↦ ∫ ω, lambdaError γ l B ε δ T ω ^ 2 ∂μ) atTop
          (𝓝 (lambdaMSE γ l w v B)) by
    have hfun : (fun n ↦ ∫ ω, stepError γ B ε δ n ω ^ 2 ∂μ) = stepMSE γ w v B := funext h12.1
    obtain ⟨-, hmono, hanti, -⟩ := stepMSE_ge hγ0 hγ1 w v B
    refine ⟨h12.1, ?_, h12.2, fun hγ hw hBv ↦ ?_⟩
    · rw [hfun]
      rcases le_total (B ^ 2 + v) (w / (1 - γ ^ 2)) with h | h
      · exact Or.inl (hmono h)
      · exact Or.inr (hanti h)
    -- The variance of the value errors is nonnegative.
    have hv : 0 ≤ v := by
      have := hδδ 0 0
      simp only [↓reduceIte] at this
      rw [← this]
      exact integral_nonneg fun ω ↦ mul_self_nonneg _
    obtain ⟨l, hl, hlt⟩ := exists_lambda_lt hγ hγ1 hw hv hBv
    exact ⟨l, hl, h12.2 l hl.1.le hl.2.le, fun n hn ↦ (h12.1 n).symm ▸ hlt n hn⟩
  refine ⟨fun n ↦ ?_, fun l hl0 hl1 ↦ ?_⟩
  · have hform : ∀ ω, stepError γ B ε δ n ω = γ ^ n * B + ∑ t ∈ range n, γ ^ t * ε t ω +
        ∑ k ∈ ({n} : Finset ℕ), γ ^ n * δ k ω := by
      intro ω; simp only [stepError, sum_singleton]; ring
    simp only [hform]
    rw [integral_sq_lin hε hδ hε0 hδ0 hεε hδδ hεδ, sum_singleton]
    have hgeom : ∑ t ∈ range n, (γ ^ t) ^ 2 = (1 - γ ^ (2 * n)) / (1 - γ ^ 2) := by
      have : ∑ t ∈ range n, (γ ^ t) ^ 2 = ∑ t ∈ range n, (γ ^ 2) ^ t :=
        sum_congr rfl fun t _ ↦ by ring
      have hne : (1 : ℝ) - γ ^ 2 ≠ 0 := by linarith
      have hne' : γ ^ 2 - 1 ≠ 0 := by linarith
      rw [this, geom_sum_eq hγ2.ne, pow_mul, div_eq_div_iff hne' hne]
      ring
    rw [hgeom, stepMSE]
    ring
  · -- The limits of the three sums.
    set r := γ * l
    have hr0 : 0 ≤ r := mul_nonneg hγ0 hl0
    have hr1 : r < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hγ0 hl1) hγ1
    have hr2 : r ^ 2 < 1 := by nlinarith
    have hgeo := (hasSum_geometric_of_lt_one (sq_nonneg r) hr2).tendsto_sum_nat
    have hgeo1 := (hasSum_geometric_of_lt_one hr0 hr1).tendsto_sum_nat
    have hpow : Tendsto (fun T : ℕ ↦ r ^ T) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have e1 : ∀ T, ∑ n ∈ range T, (1 - l) * l ^ n * γ ^ (n + 1) + l ^ T * γ ^ (T + 1) =
        (1 - l) * γ * ∑ n ∈ range T, r ^ n + γ * r ^ T := by
      intro T
      rw [mul_sum]
      congr 1
      · exact sum_congr rfl fun n _ ↦ by simp only [r]; ring
      · simp only [r]; ring
    have e2 : ∀ T, ∑ t ∈ range (T + 1), ((γ * l) ^ t) ^ 2 = ∑ t ∈ range (T + 1), (r ^ 2) ^ t :=
      fun T ↦ sum_congr rfl fun t _ ↦ by simp only [r]; ring
    have e3 : ∀ T, ∑ n ∈ range T, ((1 - l) * l ^ n * γ ^ (n + 1)) ^ 2 + (l ^ T * γ ^ (T + 1)) ^ 2 =
        ((1 - l) * γ) ^ 2 * ∑ n ∈ range T, (r ^ 2) ^ n + γ ^ 2 * (r ^ T) ^ 2 := by
      intro T
      rw [mul_sum]
      congr 1
      · exact sum_congr rfl fun n _ ↦ by simp only [r]; ring
      · simp only [r]; ring
    have hlim : Tendsto (fun T : ℕ ↦
        (B * ((1 - l) * γ * ∑ n ∈ range T, r ^ n + γ * r ^ T)) ^ 2 +
          w * ∑ t ∈ range (T + 1), (r ^ 2) ^ t +
          v * (((1 - l) * γ) ^ 2 * ∑ n ∈ range T, (r ^ 2) ^ n + γ ^ 2 * (r ^ T) ^ 2)) atTop
        (𝓝 ((B * ((1 - l) * γ * (1 - r)⁻¹ + γ * 0)) ^ 2 + w * (1 - r ^ 2)⁻¹ +
          v * (((1 - l) * γ) ^ 2 * (1 - r ^ 2)⁻¹ + γ ^ 2 * 0 ^ 2))) := by
      refine ((((hgeo1.const_mul _).add (hpow.const_mul _)).const_mul B).pow 2).add
        ((hgeo.comp (tendsto_add_atTop_nat 1)).const_mul w) |>.add
        (((hgeo.const_mul _).add ((hpow.pow 2).const_mul _)).const_mul v)
    have hval : (B * ((1 - l) * γ * (1 - r)⁻¹ + γ * 0)) ^ 2 + w * (1 - r ^ 2)⁻¹ +
        v * (((1 - l) * γ) ^ 2 * (1 - r ^ 2)⁻¹ + γ ^ 2 * 0 ^ 2) = lambdaMSE γ l w v B := by
      have h1 : 1 - r ≠ 0 := by linarith
      have h2 : 1 - γ ^ 2 * l ^ 2 ≠ 0 := by
        have : γ ^ 2 * l ^ 2 = r ^ 2 := by simp only [r]; ring
        rw [this]; linarith
      have h3 : 1 - r ^ 2 = 1 - γ ^ 2 * l ^ 2 := by simp only [r]; ring
      simp only [lambdaMSE, h3, show γ * l = r from rfl]
      field_simp
      ring
    rw [hval] at hlim
    refine hlim.congr fun T ↦ ?_
    rw [integral_sq_lambdaError hε hδ hε0 hδ0 hεε hδδ hεδ, e1, e2, e3]

end Errors

end Cslib.MachineLearning.StepReturnError
