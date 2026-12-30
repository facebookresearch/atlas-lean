/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Analysis.Matrix.KacMurdockSzego
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thinned averages

Markov chain Monte Carlo runs often keep only every $k$-th term of the chain. Does the average of
the kept terms estimate the mean better? The answer depends only on the covariances of the terms,
not on the Markov property, so the statements are for any sequence with stationary covariances.

* `variance_mean_le_variance_thinned_mean`: for square-integrable terms with
  $\mathrm{Cov}(X_s, X_t) = \gamma(|s - t|)$, $k \ge 1$ and $n \ge 1$, the mean of the first $kn$
  terms has at most the variance of the mean of the $n$ terms $X_0, X_k, \dots, X_{k(n-1)}$.
* `variance_thinned_mean_geometric`: for square-integrable terms with
  $\mathrm{Cov}(X_s, X_t) = v r^{|s - t|}$, $n^2$ times the variance of the mean of
  $X_0, X_k, \dots, X_{k(n-1)}$ is $v$ times the sum of the entries of the Kac–Murdock–Szegő matrix
  with parameter $\rho = r^k$, it has a closed form for $\rho \ne 1$, and for $|r| < 1$ and
  $k \ge 1$, $n$ times this variance tends to $v(1 + \rho)/(1 - \rho)$.
* `thinning_cost`: with a cost $c \ge 0$ for each kept term, in units of one step of the sequence,
  keeping every second term lowers the product of the limiting variance and the cost per kept term
  exactly when $(1 - r)^2 < 2cr$, for $0 < r < 1$; it never does for $-1 < r \le 0$; and for
  $0 < r < 1$ every $k \ge 2$ lowers the product when the cost is large enough.

**Reading.** At a fixed length of the run, keeping every $k$-th term never lowers the variance of
the average. With the cost of using a term counted, thinning can pay: for covariances
$v r^{|s - t|}$ with $r = 9/10$, keeping every second term lowers the limiting variance times the
cost per kept term as soon as $c > 1/180$, while for $-1 < r \le 0$ it never does.

## References

* P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, Springer, 1991, §7.1.
* C. J. Geyer, *Practical Markov chain Monte Carlo*, Statistical Science 7 (1992).
* S. N. MacEachern and L. M. Berliner, *Subsampling the Gibbs sampler*, The American Statistician 48
  (1994).
* A. B. Owen, *Statistically efficient thinning of a Markov chain sampler*, Journal of Computational
  and Graphical Statistics 26 (2017).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

namespace MathlibExt.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

-- The sum over the first `k n` indices, cut into the `k` phases `k i + r`.
private lemma sum_range_mul_eq (X : ℕ → ℝ) (k n : ℕ) :
    ∑ t ∈ range (k * n), X t = ∑ r ∈ range k, ∑ i ∈ range n, X (k * i + r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_range_succ]

-- The variance of the sum of `X (k i + r)` over `i < n` does not depend on the phase `r`.
private lemma variance_phase [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P)
    {γ : ℕ → ℝ} (hcov : ∀ s t, cov[X s, X t; P] = γ (Nat.dist s t)) (k n r : ℕ) :
    Var[(fun ω => ∑ i ∈ range n, X (k * i + r) ω); P] =
      ∑ i ∈ range n, ∑ j ∈ range n, γ (k * Nat.dist i j) := by
  rw [variance_fun_sum' fun i _ => hX _]
  simp only [hcov, Nat.dist_add_add_right, Nat.dist_mul_left]

-- Dividing by a constant divides the variance by its square.
private lemma variance_div (S : Ω → ℝ) (c : ℝ) :
    Var[(fun ω => S ω / c); P] = Var[S; P] / c ^ 2 := by
  have : (fun ω => S ω / c) = fun ω => c⁻¹ * S ω := by
    funext ω
    ring
  rw [this, variance_const_mul, inv_pow, inv_mul_eq_div]

/-- **For a sequence of square-integrable random variables with stationary covariances, $k \ge 1$
and $n \ge 1$, the mean of the first $kn$ terms has at most the variance of the mean of the $n$
terms $X_0, X_k, \dots, X_{k(n-1)}$.** Let $X_0, X_1, \dots$ be square-integrable real random
variables under a finite measure $P$, and let $\gamma$ be a real function with
$\mathrm{Cov}(X_s, X_t) = \gamma(|s - t|)$ for all $s, t$. For $k \ge 1$ and $n \ge 1$, the variance
of $\frac{1}{kn} \sum_{t < kn} X_t$ is at most the variance of $\frac1n \sum_{i < n} X_{ki}$.

Source: in substance, this comparison is that of C. J. Geyer, *Practical Markov chain Monte Carlo*,
Statistical Science 7 (1992), and of S. N. MacEachern and L. M. Berliner, *Subsampling the Gibbs
sampler*, The American Statistician 48 (1994). Derived here: the proof. -/
theorem variance_mean_le_variance_thinned_mean [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, MemLp (X t) 2 P) {γ : ℕ → ℝ}
    (hcov : ∀ s t, cov[X s, X t; P] = γ (Nat.dist s t)) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Var[(fun ω => (∑ t ∈ range (k * n), X t ω) / (k * n : ℕ)); P] ≤
      Var[(fun ω => (∑ i ∈ range n, X (k * i) ω) / n); P] := by
  obtain ⟨Q, hQ⟩ : ∃ Q, ∑ i ∈ range n, ∑ j ∈ range n, γ (k * Nat.dist i j) = Q := ⟨_, rfl⟩
  have hY : ∀ r, MemLp (fun ω => ∑ i ∈ range n, X (k * i + r) ω) 2 P :=
    fun r => memLp_finsetSum _ fun i _ => hX _
  have hfull : Var[(fun ω => ∑ t ∈ range (k * n), X t ω); P] ≤ (k : ℝ) ^ 2 * Q := by
    have heq : (fun ω => ∑ t ∈ range (k * n), X t ω) =
        fun ω => ∑ r ∈ range k, (fun ω => ∑ i ∈ range n, X (k * i + r) ω) ω := by
      funext ω
      exact sum_range_mul_eq (fun t => X t ω) k n
    rw [heq, variance_fun_sum' fun r _ => hY r]
    have hc : ∀ r r', cov[fun ω => ∑ i ∈ range n, X (k * i + r) ω,
        fun ω => ∑ i ∈ range n, X (k * i + r') ω; P] ≤ Q := by
      intro r r'
      have h0 := variance_nonneg (fun ω => (∑ i ∈ range n, X (k * i + r) ω) -
        ∑ i ∈ range n, X (k * i + r') ω) P
      rw [variance_fun_sub (hY r) (hY r'), variance_phase hX hcov, variance_phase hX hcov,
        hQ] at h0
      linarith
    calc ∑ r ∈ range k, ∑ r' ∈ range k, cov[fun ω => ∑ i ∈ range n, X (k * i + r) ω,
          fun ω => ∑ i ∈ range n, X (k * i + r') ω; P]
        ≤ ∑ r ∈ range k, ∑ r' ∈ range k, Q := sum_le_sum fun r _ => sum_le_sum fun r' _ => hc r r'
      _ = (k : ℝ) ^ 2 * Q := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring
  have hthin : Var[(fun ω => ∑ i ∈ range n, X (k * i) ω); P] = Q := by
    simpa [hQ] using variance_phase hX hcov k n 0
  rw [variance_div, variance_div, hthin]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc Var[(fun ω => ∑ t ∈ range (k * n), X t ω); P] * (n : ℝ) ^ 2
      ≤ (k : ℝ) ^ 2 * Q * (n : ℝ) ^ 2 := by gcongr
    _ = Q * ((k : ℝ) * n) ^ 2 := by ring

-- The sum of `ρ ^ (n - i)` over `i < n`.
private lemma sum_range_pow_sub {ρ : ℝ} (hρ : ρ ≠ 1) (n : ℕ) :
    ∑ i ∈ range n, ρ ^ (n - i) = ρ * (1 - ρ ^ n) / (1 - ρ) := by
  have h1 : (1 : ℝ) - ρ ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 - n = 1 by omega, pow_one]
    have : ∑ i ∈ range n, ρ ^ (n + 1 - i) = ρ * ∑ i ∈ range n, ρ ^ (n - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.sub_add_comm (Finset.mem_range.1 hi).le, pow_succ, mul_comm]
    rw [this, ih]
    field_simp
    ring

-- The sum of the entries `ρ ^ |i - j|` over `i, j < n`.
private lemma sum_range_pow_dist {ρ : ℝ} (hρ : ρ ≠ 1) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, ρ ^ Nat.dist i j =
      n * (1 + ρ) / (1 - ρ) - 2 * ρ * (1 - ρ ^ n) / (1 - ρ) ^ 2 := by
  have h1 : (1 : ℝ) - ρ ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib, ih]
    have hd1 : ∑ i ∈ range n, ρ ^ Nat.dist i n = ρ * (1 - ρ ^ n) / (1 - ρ) := by
      rw [← sum_range_pow_sub hρ n]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.dist_eq_sub_of_le (Finset.mem_range.1 hi).le]
    have hd2 : ∑ j ∈ range n, ρ ^ Nat.dist n j = ρ * (1 - ρ ^ n) / (1 - ρ) := by
      rw [← hd1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.dist_comm]
    rw [hd1, hd2, Nat.dist_self, pow_zero]
    push_cast
    field_simp
    ring

-- The sum of the entries of the Kac–Murdock–Szegő matrix as a double sum over ranges.
private lemma sum_kacMurdockSzego_eq (ρ : ℝ) (n : ℕ) :
    ∑ i, ∑ j, Matrix.kacMurdockSzego n ρ i j =
      ∑ i ∈ range n, ∑ j ∈ range n, ρ ^ Nat.dist i j := by
  simp only [Matrix.kacMurdockSzego, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin n, ρ ^ Nat.dist i j.val) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun j => ρ ^ Nat.dist i j) n

/-- **For square-integrable random variables with covariances $v r^{|s - t|}$, $n^2$ times the
variance of the mean of $X_0, X_k, \dots, X_{k(n-1)}$ is $v$ times the sum of the entries
$(r^k)^{|i - j|}$, $i, j < n$; for $\rho = r^k \ne 1$ it is
$v(n(1 + \rho)/(1 - \rho) - 2\rho(1 - \rho^n)/(1 - \rho)^2)$, and for $|r| < 1$ and $k \ge 1$, $n$
times the variance tends to $v(1 + \rho)/(1 - \rho)$ as $n \to \infty$.** Let $X_0, X_1, \dots$ be
square-integrable real random variables under a finite measure $P$, and let $v$ and $r$ be real
numbers with $\mathrm{Cov}(X_s, X_t) = v r^{|s - t|}$ for all $s, t$, where $r^0 = 1$. For a natural
number $k$ and $n \ge 0$, let $M_n = \frac1n \sum_{i < n} X_{ki}$, with $M_0 = 0$, and $\rho = r^k$.
Then:

1. $n^2 \operatorname{Var} M_n = v \sum_{i, j < n} \rho^{|i - j|}$, $v$ times the sum of the entries
   of the Kac–Murdock–Szegő matrix of order $n$ with parameter $\rho$;
2. if $\rho \ne 1$, then
   $n^2 \operatorname{Var} M_n = v(n(1 + \rho)/(1 - \rho) - 2\rho(1 - \rho^n)/(1 - \rho)^2)$;
3. if $|r| < 1$ and $k \ge 1$, then $n \operatorname{Var} M_n$ tends to $v(1 + \rho)/(1 - \rho)$ as
   $n \to \infty$.

Source: item 3 is, in substance, the limit of $n$ times the variance of the mean for absolutely
summable autocovariances in P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*,
Springer, 1991, §7.1, here with the autocovariances $v \rho^{|h|}$ of the thinned sequence. Derived
here: the form of item 1 with the Kac–Murdock–Szegő matrix, and the proofs of the three items. -/
theorem variance_thinned_mean_geometric [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, MemLp (X t) 2 P) {v r : ℝ}
    (hcov : ∀ s t, cov[X s, X t; P] = v * r ^ Nat.dist s t) (k : ℕ) :
    (∀ n : ℕ, (n : ℝ) ^ 2 * Var[(fun ω => (∑ i ∈ range n, X (k * i) ω) / n); P] =
      v * ∑ i, ∑ j, Matrix.kacMurdockSzego n (r ^ k) i j) ∧
    (r ^ k ≠ 1 → ∀ n : ℕ, (n : ℝ) ^ 2 * Var[(fun ω => (∑ i ∈ range n, X (k * i) ω) / n); P] =
      v * (n * (1 + r ^ k) / (1 - r ^ k) - 2 * r ^ k * (1 - (r ^ k) ^ n) / (1 - r ^ k) ^ 2)) ∧
    (|r| < 1 → 1 ≤ k → Tendsto (fun n : ℕ => (n : ℝ) *
        Var[(fun ω => (∑ i ∈ range n, X (k * i) ω) / n); P]) atTop
      (𝓝 (v * ((1 + r ^ k) / (1 - r ^ k))))) := by
  have hsum : ∀ n : ℕ, Var[(fun ω => ∑ i ∈ range n, X (k * i) ω); P] =
      v * ∑ i ∈ range n, ∑ j ∈ range n, (r ^ k) ^ Nat.dist i j := by
    intro n
    have h := variance_phase hX (γ := fun d => v * r ^ d) hcov k n 0
    simp only [add_zero] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul]
  have h1 : ∀ n : ℕ, (n : ℝ) ^ 2 * Var[(fun ω => (∑ i ∈ range n, X (k * i) ω) / n); P] =
      v * ∑ i ∈ range n, ∑ j ∈ range n, (r ^ k) ^ Nat.dist i j := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · rw [variance_div, hsum]
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      field_simp
  have h2 : r ^ k ≠ 1 → ∀ n : ℕ,
      (n : ℝ) ^ 2 * Var[(fun ω => (∑ i ∈ range n, X (k * i) ω) / n); P] =
        v * (n * (1 + r ^ k) / (1 - r ^ k) - 2 * r ^ k * (1 - (r ^ k) ^ n) / (1 - r ^ k) ^ 2) := by
    intro hρ n
    rw [h1, sum_range_pow_dist hρ]
  refine ⟨fun n => by rw [h1, sum_kacMurdockSzego_eq], h2, fun hr hk => ?_⟩
  have hρ : |r ^ k| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg r) hr (by omega)
  have hρ1 : r ^ k ≠ 1 := fun h => by rw [h, abs_one] at hρ; exact lt_irrefl _ hρ
  have h1ρ : (1 : ℝ) - r ^ k ≠ 0 := sub_ne_zero.2 (Ne.symm hρ1)
  have hpow : Tendsto (fun n : ℕ => (r ^ k) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ => v * ((1 + r ^ k) / (1 - r ^ k)) -
      v * (2 * r ^ k / (1 - r ^ k) ^ 2) * (1 - (r ^ k) ^ n) * (1 / n)) atTop
      (𝓝 (v * ((1 + r ^ k) / (1 - r ^ k)))) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul
      (v * (2 * r ^ k / (1 - r ^ k) ^ 2))).mul hinv
    simpa using (tendsto_const_nhds (x := v * ((1 + r ^ k) / (1 - r ^ k)))).sub this
  refine hlim.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h := h2 hρ1 n
  have : (n : ℝ) * Var[(fun ω => (∑ i ∈ range n, X (k * i) ω) / n); P] =
      (1 / n) * ((n : ℝ) ^ 2 * Var[(fun ω => (∑ i ∈ range n, X (k * i) ω) / n); P]) := by
    field_simp
  change _ = (n : ℝ) * Var[(fun ω => (∑ i ∈ range n, X (k * i) ω) / n); P]
  rw [this, h]
  field_simp

/-- **For $c \ge 0$ and $0 < r < 1$, $(2 + c)(1 + r^2)/(1 - r^2) < (1 + c)(1 + r)/(1 - r)$ exactly
when $(1 - r)^2 < 2cr$; the reverse non-strict inequality holds for $-1 < r \le 0$; and for
$0 < r < 1$ and $k \ge 2$, $(k + c')(1 + r^k)/(1 - r^k) < (1 + c')(1 + r)/(1 - r)$ for every large
enough $c'$.** Let $c \ge 0$ be the cost of using a kept term, in units of one step of a sequence
with covariances $v r^{|s - t|}$, $|r| < 1$, so that keeping every $k$-th term costs $k + c$ per
kept term; $n$ times the variance of the mean of $n$ kept terms tends to $v(1 + r^k)/(1 - r^k)$.
Each side below is this limiting variance times the cost per kept term, in units of $v$. Then:

1. if $0 < r < 1$: $(2 + c)(1 + r^2)/(1 - r^2) < (1 + c)(1 + r)/(1 - r)$ if and only if
   $(1 - r)^2 < 2cr$;
2. if $-1 < r \le 0$: $(1 + c)(1 + r)/(1 - r) \le (2 + c)(1 + r^2)/(1 - r^2)$;
3. if $0 < r < 1$ and $k \ge 2$, there is $c_0$ such that
   $(k + c')(1 + r^k)/(1 - r^k) < (1 + c')(1 + r)/(1 - r)$ for every $c' \ge c_0$.

Source: in substance, this cost model and the comparison of keeping every term with keeping every
second term are those of A. B. Owen, *Statistically efficient thinning of a Markov chain sampler*,
Journal of Computational and Graphical Statistics 26 (2017). Derived here: item 3 for $k \ge 3$, and
the proofs. -/
theorem thinning_cost {c : ℝ} (hc : 0 ≤ c) {r : ℝ} :
    (0 < r → r < 1 →
      ((2 + c) * ((1 + r ^ 2) / (1 - r ^ 2)) < (1 + c) * ((1 + r) / (1 - r)) ↔
        (1 - r) ^ 2 < 2 * c * r)) ∧
    (-1 < r → r ≤ 0 →
      (1 + c) * ((1 + r) / (1 - r)) ≤ (2 + c) * ((1 + r ^ 2) / (1 - r ^ 2))) ∧
    (0 < r → r < 1 → ∀ k : ℕ, 2 ≤ k → ∃ c₀ : ℝ, ∀ c' ≥ c₀,
      (k + c') * ((1 + r ^ k) / (1 - r ^ k)) < (1 + c') * ((1 + r) / (1 - r))) := by
  refine ⟨fun h0 h1 => ?_, fun h0 h1 => ?_, fun h0 h1 k hk => ?_⟩
  · have hr2 : 0 < 1 - r ^ 2 := by nlinarith
    have hr1 : 0 < 1 - r := by linarith
    have e : (1 + r) / (1 - r) = (1 + r) ^ 2 / (1 - r ^ 2) := by
      field_simp
      ring
    rw [e, ← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hr2]
    constructor <;> intro h <;> nlinarith
  · have hr2 : 0 < 1 - r ^ 2 := by nlinarith
    have hr1 : 0 < 1 - r := by linarith
    have e : (1 + r) / (1 - r) = (1 + r) ^ 2 / (1 - r ^ 2) := by
      field_simp
      ring
    rw [e, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hr2]
    nlinarith [mul_nonneg hc (neg_nonneg.2 h1)]
  · have hrk : r ^ k < r := pow_lt_self_of_lt_one₀ h0 h1 (by omega)
    have hrk0 : 0 < r ^ k := pow_pos h0 k
    have hA : (1 + r ^ k) / (1 - r ^ k) < (1 + r) / (1 - r) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    set A := (1 + r ^ k) / (1 - r ^ k)
    set B := (1 + r) / (1 - r)
    refine ⟨(k * A - B) / (B - A) + 1, fun c' hc' => ?_⟩
    have hBA : 0 < B - A := by linarith
    have : (k * A - B) / (B - A) < c' := by linarith
    rw [div_lt_iff₀ hBA] at this
    nlinarith

end MathlibExt.Probability
