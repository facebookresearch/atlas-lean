/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.OldAndNewSamples

@[expose] public section

/-!
# Tests for old and new samples

The estimates are square-integrable and uncorrelated, with variances $v,u$ and biases $0,b$. In the
sample examples there are $n \ge 1$ new and $m \ge 1$ old pairwise independent square-integrable
observations of common variance $\sigma^2$ and respective means $\mu$ and $\mu+b$.

* One new and one old result with variance $1$ and bias $1$: the average of both has mean squared
  error $3/4$, the new result alone $1$.
* Without bias, the weight $m/(n + m)$ of the average of all results is the best weight.
* With $b^2 = \sigma^2(1/n + 1/m)$, the average of all results is at least as good as the new
  results alone.
* For $\sigma^2 = 1/4$ and $b = 1/20$, $k = \sigma^2/(\sigma^2/m + b^2) < 100$ for every $m \ge 1$.
* For $v = 0$ and $u + b^2 > 0$, the mean squared error is $0$ exactly at the weight $0$.
* For $v = 1$, $u = 0$ and $|b| \le 1$, the weight $1/2$ has mean squared error at most $1/2$.
* The weight $1$ gives the mean squared error $u + b^2$, the variance plus the squared bias.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.OldAndNewSamples

namespace MathlibExtTest.Probability.Statistics.OldAndNewSamples

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- One new and one old result with variance $1$ and bias $1$, pairwise independent: the average of
both has mean squared error $3/4$, the new result alone $1$. -/
example {X Y : Fin 1 → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) (hY : ∀ j, MemLp (Y j) 2 P)
    (hind : Pairwise fun i j => IndepFun (Sum.elim X Y i) (Sum.elim X Y j) P)
    (hmX : ∀ i, P[X i] = 0) (hmY : ∀ j, P[Y j] = 0 + 1)
    (hvX : ∀ i, variance (X i) P = 1) (hvY : ∀ j, variance (Y j) P = 1) :
    ∫ ω, ((∑ i, X i ω + ∑ j, Y j ω) / (1 + 1) - 0) ^ 2 ∂P = 3 / 4 ∧
      ∫ ω, ((∑ i, X i ω) / 1 - 0) ^ 2 ∂P = 1 := by
  obtain ⟨h1, h2, -, -⟩ := pooling (le_refl 1) (le_refl 1) hX hY hind hmX hmY hvX hvY
  push_cast at h1 h2
  refine ⟨by rw [h2]; norm_num, by rw [h1]; norm_num⟩

/-- Without bias, for $n,m \ge 1$ and uncorrelated square-integrable averages with variances
$\sigma^2/n$ and $\sigma^2/m$, $\sigma^2 > 0$, the weight $m/(n + m)$ gives the least mean squared
error. -/
example {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {σ2 : ℝ} (hσ : 0 < σ2) {F O : Ω → ℝ}
    (hF : MemLp F 2 P) (hO : MemLp O 2 P) (hcov : cov[F, O; P] = 0)
    (hv : variance F P = σ2 / n) (hu : variance O P = σ2 / m) (hb : P[O] - P[F] = 0) :
    ∫ ω, ((1 - m / (n + m)) * F ω + m / (n + m) * O ω - P[F]) ^ 2 ∂P =
      σ2 / n * (σ2 / m + 0 ^ 2) / (σ2 / n + σ2 / m + 0 ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨-, -, heq, -, -, -⟩ := best_weight hF hO hcov hv hu hb (by positivity)
  refine (heq _).2 ?_
  field_simp
  ring

/-- With $b^2 = \sigma^2(1/n + 1/m)$, the average of all results is at least as good as the average
of the new results. -/
example {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {X : Fin n → Ω → ℝ} {Y : Fin m → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (hY : ∀ j, MemLp (Y j) 2 P)
    (hind : Pairwise fun i j => IndepFun (Sum.elim X Y i) (Sum.elim X Y j) P) {μ b σ2 : ℝ}
    (hmX : ∀ i, P[X i] = μ) (hmY : ∀ j, P[Y j] = μ + b) (hvX : ∀ i, variance (X i) P = σ2)
    (hvY : ∀ j, variance (Y j) P = σ2) (hth : b ^ 2 = σ2 * (1 / n + 1 / m)) :
    ∫ ω, ((∑ i, X i ω + ∑ j, Y j ω) / (n + m) - μ) ^ 2 ∂P ≤
      ∫ ω, ((∑ i, X i ω) / n - μ) ^ 2 ∂P :=
  (pooling hn hm hX hY hind hmX hmY hvX hvY).2.2.2.2 hth.le

/-- For $\sigma^2 = 1/4$ and $b = 1/20$, $k = \sigma^2/(\sigma^2/m + b^2) < 100$ for every
$m \ge 1$. -/
example {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {X : Fin n → Ω → ℝ} {Y : Fin m → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (hY : ∀ j, MemLp (Y j) 2 P)
    (hind : Pairwise fun i j => IndepFun (Sum.elim X Y i) (Sum.elim X Y j) P) {μ : ℝ}
    (hmX : ∀ i, P[X i] = μ) (hmY : ∀ j, P[Y j] = μ + 1 / 20)
    (hvX : ∀ i, variance (X i) P = 1 / 4) (hvY : ∀ j, variance (Y j) P = 1 / 4) :
    (1 / 4 : ℝ) / ((1 / 4) / m + (1 / 20) ^ 2) < 100 := by
  have h := (worth_of_old_results hn hm hX hY hind hmX hmY hvX hvY (by norm_num)).2.2.2.2.2
    (by norm_num)
  norm_num at h ⊢
  linarith

/-- For $v = 0$ and $u + b^2 > 0$, the mean squared error is $0$ exactly at the weight $0$. -/
example {F O : Ω → ℝ} (hF : MemLp F 2 P) (hO : MemLp O 2 P) (hcov : cov[F, O; P] = 0)
    {u b : ℝ} (hv : variance F P = 0) (hu : variance O P = u) (hb : P[O] - P[F] = b)
    (hpos : 0 < u + b ^ 2) (w : ℝ) :
    ∫ ω, ((1 - w) * F ω + w * O ω - P[F]) ^ 2 ∂P = 0 ↔ w = 0 := by
  obtain ⟨-, -, heq, -, -, -⟩ := best_weight hF hO hcov hv hu hb (by linarith)
  have := heq w
  simp only [zero_mul, zero_div, zero_add] at this
  exact this

/-- For $v = 1$, $u = 0$ and $|b| \le 1$, the weight $1/2$ has mean squared error at most $1/2$. -/
example {F O : Ω → ℝ} (hF : MemLp F 2 P) (hO : MemLp O 2 P) (hcov : cov[F, O; P] = 0)
    {b : ℝ} (hv : variance F P = 1) (hu : variance O P = 0) (hb : P[O] - P[F] = b)
    (hbB : |b| ≤ 1) :
    ∫ ω, ((1 - 1 / 2) * F ω + 1 / 2 * O ω - P[F]) ^ 2 ∂P ≤ 1 / 2 := by
  obtain ⟨-, h2, -, -⟩ := bounded_bias hF hO hcov hv hu hb hbB (by norm_num)
  norm_num at h2 ⊢
  linarith

/-- The weight $1$ gives the mean squared error $u + b^2$. -/
example {F O : Ω → ℝ} (hF : MemLp F 2 P) (hO : MemLp O 2 P) (hcov : cov[F, O; P] = 0)
    {v u b : ℝ} (hv : variance F P = v) (hu : variance O P = u) (hb : P[O] - P[F] = b) :
    ∫ ω, (O ω - P[F]) ^ 2 ∂P = u + b ^ 2 := by
  have h := weighted_error hF hO hcov hv hu hb 1
  simp only [sub_self, zero_mul, zero_add, one_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_pow] at h
  exact h

end MathlibExtTest.Probability.Statistics.OldAndNewSamples
