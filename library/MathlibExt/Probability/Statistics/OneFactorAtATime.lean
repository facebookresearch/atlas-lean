/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.LinearModel.BlueCovariance
public import MathlibExt.Probability.Statistics.LinearModel.FactorialOLS

import Mathlib.Algebra.Order.Chebyshev

/-!
# One component at a time, or all at once?

A system has $K$ components, each of which can be switched off or on, and noisy runs are made to
judge what each component brings. An ablation study runs the default, with every component off,
and $K$ variants in which one component is switched on. Would it be better to change many
components in every run?

Run $i$ has settings $x_{ij} \in [-1, 1]$ for the components $j = 1, \dots, K$, with $-1$ for off
and $1$ for on, chosen before the runs, and the result $y_i = \beta_0 + \sum_j \beta_j x_{ij} +
\varepsilon_i$. The noises $\varepsilon_i$ have mean $0$ and variance $\sigma^2$, and the noises of
two different runs are uncorrelated. Different runs may have the same settings; the noise
distributions need not be identical. The effect of switching component $j$ on is $2\beta_j$. The
model assumes that the effects add up; only `with_interaction` adds an interaction between two
components.

* `response`: the result $\beta_0 + \sum_j \beta_j x_{ij} + e_i$ of run $i$.
* `IsBalancedComponent`: component $j$ has the settings $\pm 1$, sums to $0$ over the runs and is
  orthogonal to every other component.
* `one_at_a_time`: with $n_0 \ge 1$ default runs and $n_1 \ge 1$ runs with only $j$ on, the
  difference of the two means is unbiased for $2\beta_j$, with variance
  $\sigma^2 (1/n_0 + 1/n_1)$.
* `best_split`: for $n_0, n_1 > 0$, $(1/n_0 + 1/n_1)(n_0 + K n_1) \ge (1 + \sqrt K)^2$, with
  equality exactly when $n_0 = \sqrt K\, n_1$, and the product is $2(K + 1)$ for $n_0 = n_1$.
* `all_at_once`: if component $j$ is balanced and there are $N \ge 1$ runs, the mean of the runs
  with $j$ on minus the mean of the runs with $j$ off is $(2/N) \sum_i x_{ij} y_i$, unbiased for
  $2\beta_j$, with variance $4\sigma^2/N$.
* `four_sigma_sq_div_card_le_variance`: with settings in $[-1, 1]$ and $N$ runs, every unbiased
  linear estimate of $2\beta_j$ has variance at least $4\sigma^2/N$; for $\sigma \ne 0$ equality
  holds exactly when component $j$ is balanced and the weights are $2 x_{ij}/N$.
* `with_interaction`: with a term $\gamma x_{ia} x_{ib}$, $a \ne b$, and integrable noises of mean
  $0$ on a finite set of runs, the one-at-a-time estimate for $a$ from two nonempty groups has mean
  $2\beta_a - 2\gamma$. For $N \ge 1$ runs and a balanced component $c$, the balanced estimate has
  mean $2\beta_c + (2\gamma/N) \sum_i x_{ic} x_{ia} x_{ib}$, which is $2\beta_a$ for $c = a$ when
  the settings of $b$ sum to $0$.
* `exists_balanced_design`: for $K + 1 \le 2^m$ there are $K$ components, all balanced, on the
  $2^m$ runs given by the on–off patterns of $m$ factors.

**Reading.** In the additive linear model above, take $K \ge 1$, positive integer counts $n_0$ of
default runs and $n_1$ of runs of each variant, and $N = n_0 + K n_1$. One component at a time
estimates each effect with variance at least $(1 + \sqrt K)^2 \sigma^2/N$, and with variance $2(K +
1)\sigma^2/N$ for equal counts. The positive-real relaxation of the split factor reaches its lower
bound at $n_0 = \sqrt K\, n_1$; actual counts must be integers. With $N \ge 1$ runs, a design in
which every component is balanced estimates each effect with variance $4\sigma^2/N$, the least
possible for an unbiased linear estimate with settings in $[-1, 1]$. For $K = 10$ the relaxed bound,
equal-count variance and balanced variance are about $17.3\sigma^2/N$, $22\sigma^2/N$ and
$4\sigma^2/N$ (decimal comparison not formalized). With $N = 16$ runs, a design for $10$ balanced
components exists. Substituting in the variance formulas gives $\sigma^2/4$ per effect for this
design and $7\sigma^2/6$ for one at a time with $6$ default runs and one run of each variant
(numerical variance comparison not formalized). For $K = 1$, one at a time with equal numbers is
itself balanced, and both give $4\sigma^2/N$. The price is the assumption that the effects add up.
With an interaction $\gamma x_{ia} x_{ib}$, one at a time measures the effect of $a$ with every
other component off, $2\beta_a - 2\gamma$, while a design in which $a$ is balanced and the settings
of $b$ sum to $0$ measures $2\beta_a$, the mean of the effects of $a$ with $b$ off and with $b$ on
(not formalized as such a mean). In a design with few runs an interaction can also enter the
estimate of a third component: take each of the four sign pairs $(x_{i1},x_{i2})$ once and set
$x_{i3} = x_{i1} x_{i2}$. All three components are balanced, and with an interaction between
components $1$ and $2$ the estimate of $2\beta_3$ has mean $2\beta_3 + 2\gamma$.

**Not claimed:** that the effects add up in practice, that arbitrary multilevel effects are
estimated, or that the same variance comparison holds for unequal noise variances or unequal run
costs.

## References

* H. Hotelling, *Some improvements in weighing and other experimental techniques*, Annals of
  Mathematical Statistics 15 (1944) (not read; unverified).
* R. A. Fisher, *The Design of Experiments*, Oliver and Boyd, 1935 (not read; unverified).
* R. L. Plackett and J. P. Burman, *The design of optimum multifactorial experiments*, Biometrika 33
  (1946) (not read; unverified).
* J. J. Sylvester, *Thoughts on inverse orthogonal matrices, simultaneous sign-successions, and
  tessellated pavements in two or more colours*, Philosophical Magazine 34 (1867) (not read;
  unverified).
* C. W. Dunnett, *A multiple comparison procedure for comparing several treatments with a control*,
  Journal of the American Statistical Association 50 (1955) (not read; unverified).
* C. F. Gauss, *Theoria combinationis observationum erroribus minimis obnoxiae* (1823); A. C.
  Aitken, “On Least Squares and Linear Combination of Observations,” *Proceedings of the Royal
  Society of Edinburgh* 55 (1936), 42–48, DOI `10.1017/S0370164600014346` (not read; unverified).
* E. Bernstein and U. Vazirani, *Quantum complexity theory*, SIAM J. Comput. 26 (1997), 1411–1473,
  Section 8.4 (not read; unverified).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability.Statistics.OneFactorAtATime

variable {ι Ω : Type*} {K : ℕ}

/-- **Result of a run when the effects of the components add up.** Let $K$ be a natural number,
$x_{ik}$ the setting of component $k \in \{1, \dots, K\}$ in run $i$, $\beta_0, \beta_1, \dots,
\beta_K$ real numbers and $e_i$ a real number for every run, the noise of the run. The result of run
$i$ is $\beta_0 + \sum_{k=1}^{K} \beta_k x_{ik} + e_i$.

Source: introduced here as notation. -/
def response (β₀ : ℝ) (β : Fin K → ℝ) (x : ι → Fin K → ℝ) (e : ι → ℝ) (i : ι) : ℝ :=
  β₀ + ∑ k, β k * x i k + e i

/-- **A component that is balanced and orthogonal to the other components.** Let a finite set of
runs be given and, in run $i$, real settings $x_{ik}$ of the components $k \in \{1, \dots, K\}$.
Component $j$ is balanced when $x_{ij} \in \{-1, 1\}$ for every run $i$, $\sum_i x_{ij} = 0$, and
$\sum_i x_{ij} x_{ik} = 0$ for every component $k \ne j$: it is on, with the setting $1$, in half
of the runs, and its settings are orthogonal to those of every other component.

Source: introduced here as notation. -/
def IsBalancedComponent [Fintype ι] (x : ι → Fin K → ℝ) (j : Fin K) : Prop :=
  (∀ i, x i j = 1 ∨ x i j = -1) ∧ ∑ i, x i j = 0 ∧ ∀ k, k ≠ j → ∑ i, x i j * x i k = 0

-- The integral of `c + ∑_{i ∈ s} w_i ε_i` is `c` for integrable noises of mean zero.
private theorem integral_affine [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : Ω → ι → ℝ} (hint : ∀ i, Integrable (fun ω => ε ω i) μ)
    (hmean : ∀ i, ∫ ω, ε ω i ∂μ = 0) (s : Finset ι) (c : ℝ) (w : ι → ℝ) :
    ∫ ω, (c + ∑ i ∈ s, w i * ε ω i) ∂μ = c := by
  rw [integral_add (integrable_const c)
      (integrable_finsetSum s fun i _ => (hint i).const_mul (w i)),
    integral_finsetSum s fun i _ => (hint i).const_mul (w i)]
  simp [integral_const_mul, hmean]

-- The variance of `c + ∑_{i ∈ s} w_i ε_i` is `σ² ∑_{i ∈ s} w_i²` for uncorrelated noises of
-- variance `σ²`.
private theorem variance_affine [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [DecidableEq ι] {ε : Ω → ι → ℝ} (σ : ℝ) (hL2 : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hcov : ∀ i i', cov[fun ω => ε ω i, fun ω => ε ω i'; μ] = if i = i' then σ ^ 2 else 0)
    (s : Finset ι) (c : ℝ) (w : ι → ℝ) :
    Var[fun ω => c + ∑ i ∈ s, w i * ε ω i; μ] = σ ^ 2 * ∑ i ∈ s, w i ^ 2 := by
  have hX : ∀ i ∈ s, MemLp (fun ω => w i * ε ω i) 2 μ := fun i _ => (hL2 i).const_mul (w i)
  have hS : MemLp (fun ω => ∑ i ∈ s, w i * ε ω i) 2 μ := by
    exact memLp_finsetSum s hX
  have h1 : Var[fun ω => c + ∑ i ∈ s, w i * ε ω i; μ] =
      Var[fun ω => ∑ i ∈ s, w i * ε ω i; μ] := by
    have := variance_add_const hS.aestronglyMeasurable c
    simpa only [add_comm] using this
  rw [h1, ← covariance_self hS.aestronglyMeasurable.aemeasurable,
    covariance_fun_sum_fun_sum' hX hX]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.sum_ite_eq, hi]
  ring

-- A linear combination of the responses, coordinate by coordinate.
private theorem sum_mul_response [Fintype ι] (w : ι → ℝ) (β₀ : ℝ) (β : Fin K → ℝ)
    (x : ι → Fin K → ℝ) (e : ι → ℝ) :
    ∑ i, w i * response β₀ β x e i =
      (β₀ * ∑ i, w i + ∑ k, β k * ∑ i, w i * x i k) + ∑ i, w i * e i := by
  simp only [response, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i k => w i * (β k * x i k))]
  congr 1
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

-- The sum of the coefficients weighted by `+1` at `j` and `-1` elsewhere.
private theorem sum_mul_ite_one_neg_one (β : Fin K → ℝ) (j : Fin K) :
    ∑ k, β k * (if k = j then 1 else -1) = 2 * β j - ∑ k, β k := by
  have : ∀ k, β k * (if k = j then 1 else -1) = 2 * (if k = j then β k else 0) - β k := by
    intro k; split_ifs <;> ring
  simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

-- The runs where every component is off and those where only `j` is on are disjoint.
private theorem disjoint_default_variant (x : ι → Fin K → ℝ) (j : Fin K) {D V : Finset ι}
    (hxD : ∀ i ∈ D, ∀ k, x i k = -1) (hxV : ∀ i ∈ V, ∀ k, x i k = if k = j then 1 else -1) :
    Disjoint D V := by
  rw [Finset.disjoint_left]
  intro i hiD hiV
  have h1 := hxD i hiD j
  have h2 := hxV i hiV j
  simp only [ite_true] at h2
  linarith

-- The difference of the means over two disjoint nonempty groups of runs whose values are a
-- constant of the group plus a noise.
private theorem diff_means_eq [DecidableEq ι] {D V : Finset ι} (hDV : Disjoint D V)
    (hD : D.Nonempty) (hV : V.Nonempty) (cD cV : ℝ) (f e : ι → ℝ) (hfD : ∀ i ∈ D, f i = cD + e i)
    (hfV : ∀ i ∈ V, f i = cV + e i) :
    (∑ i ∈ V, f i) / V.card - (∑ i ∈ D, f i) / D.card =
      (cV - cD) + ∑ i ∈ D ∪ V,
        (if i ∈ V then (V.card : ℝ)⁻¹ else -(D.card : ℝ)⁻¹) * e i := by
  have hDc : (D.card : ℝ) ≠ 0 := by exact_mod_cast hD.card_pos.ne'
  have hVc : (V.card : ℝ) ≠ 0 := by exact_mod_cast hV.card_pos.ne'
  have sD : ∑ i ∈ D, f i = D.card * cD + ∑ i ∈ D, e i := by
    rw [Finset.sum_congr rfl hfD, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have sV : ∑ i ∈ V, f i = V.card * cV + ∑ i ∈ V, e i := by
    rw [Finset.sum_congr rfl hfV, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have wD : ∑ i ∈ D, (if i ∈ V then (V.card : ℝ)⁻¹ else -(D.card : ℝ)⁻¹) * e i =
      -(D.card : ℝ)⁻¹ * ∑ i ∈ D, e i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.disjoint_left.mp hDV hi)]
  have wV : ∑ i ∈ V, (if i ∈ V then (V.card : ℝ)⁻¹ else -(D.card : ℝ)⁻¹) * e i =
      (V.card : ℝ)⁻¹ * ∑ i ∈ V, e i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]
  rw [Finset.sum_union hDV, wD, wV, sD, sV]
  field_simp
  ring

-- The sum of the squared weights of a difference of two means.
private theorem sum_sq_weights [DecidableEq ι] {D V : Finset ι} (hDV : Disjoint D V)
    (hD : D.Nonempty) (hV : V.Nonempty) :
    ∑ i ∈ D ∪ V, (if i ∈ V then (V.card : ℝ)⁻¹ else -(D.card : ℝ)⁻¹) ^ 2 =
      1 / D.card + 1 / V.card := by
  have hDc : (D.card : ℝ) ≠ 0 := by exact_mod_cast hD.card_pos.ne'
  have hVc : (V.card : ℝ) ≠ 0 := by exact_mod_cast hV.card_pos.ne'
  have wD : ∑ i ∈ D, (if i ∈ V then (V.card : ℝ)⁻¹ else -(D.card : ℝ)⁻¹) ^ 2 =
      D.card * (D.card : ℝ)⁻¹ ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => by
      rw [ite_eq_right (Finset.disjoint_left.mp hDV hi)]; ring
  have wV : ∑ i ∈ V, (if i ∈ V then (V.card : ℝ)⁻¹ else -(D.card : ℝ)⁻¹) ^ 2 =
      V.card * (V.card : ℝ)⁻¹ ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]
  rw [Finset.sum_union hDV, wD, wV]
  field_simp

-- For a balanced component `c`, the settings of `c` weighted with the responses.
private theorem sum_mul_response_balanced [Fintype ι] {x : ι → Fin K → ℝ} {c : Fin K}
    (hc : IsBalancedComponent x c) (β₀ : ℝ) (β : Fin K → ℝ) (e : ι → ℝ) :
    ∑ i, x i c * response β₀ β x e i =
      (Fintype.card ι : ℝ) * β c + ∑ i, x i c * e i := by
  obtain ⟨hpm, hsum, horth⟩ := hc
  rw [sum_mul_response, hsum, mul_zero, zero_add]
  congr 1
  rw [Finset.sum_eq_single c]
  · have : ∑ i, x i c * x i c = Fintype.card ι := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rcases hpm i with h | h <;> rw [h] <;> norm_num
    rw [this]; ring
  · intro k _ hk; rw [horth k hk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- **In the additive linear model $y_i = \beta_0 + \sum_k \beta_k x_{ik} + \varepsilon_i$ with
fixed settings and uncorrelated noises of mean $0$ and variance $\sigma^2$, the mean of $n_1 \ge 1$
runs with only $j$ on minus the mean of $n_0 \ge 1$ all-off runs estimates $2\beta_j$ without bias
and with variance $\sigma^2(1/n_0 + 1/n_1)$, with $1$ for on and $-1$ for off.** Let the components
$k = 1, \dots, K$ have in run $i$ the settings $x_{ik}$, chosen before the runs, and let the result
of run $i$ be $y_i = \beta_0 + \sum_k \beta_k x_{ik} + \varepsilon_i$, where $\beta_0, \beta_1,
\dots, \beta_K$ are real numbers and the noises $\varepsilon_i$ are random variables on a
probability space with finite second moments, mean $0$, variance $\sigma^2$ and covariance $0$ for
two different runs. Let $D$ be a nonempty finite set of runs in which every component is off,
$x_{ik} = -1$ for all $k$, and $V$ a nonempty finite set of runs in which only component $j$ is on,
$x_{ij} = 1$ and $x_{ik} = -1$ for $k \ne j$; these two sets have no run in common. Let $n_0$ and
$n_1$ be their numbers of runs and $$E = \frac{1}{n_1} \sum_{i \in V} y_i - \frac{1}{n_0} \sum_{i
\in D} y_i.$$ Then:

1. the mean of $E$ is $2\beta_j$;
2. the variance of $E$ is $\sigma^2 (1/n_0 + 1/n_1)$.

Source: the difference between the mean of a treatment and the mean of a control, for independent
normal observations of common variance, is the comparison of C. W. Dunnett, *A multiple comparison
procedure for comparing several treatments with a control*, Journal of the American Statistical
Association 50 (1955) (not read; unverified). Derived here: items 1 and 2 under the stated moments,
without independence or normality, for two finite groups in a possibly infinite set of runs, with
their proofs. -/
theorem one_at_a_time [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [DecidableEq ι]
    (x : ι → Fin K → ℝ) (j : Fin K) (D V : Finset ι) (hD : D.Nonempty) (hV : V.Nonempty)
    (hxD : ∀ i ∈ D, ∀ k, x i k = -1) (hxV : ∀ i ∈ V, ∀ k, x i k = if k = j then 1 else -1)
    {ε : Ω → ι → ℝ} (σ : ℝ) (hL2 : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hcov : ∀ i i', cov[fun ω => ε ω i, fun ω => ε ω i'; μ] = if i = i' then σ ^ 2 else 0)
    (hmean : ∀ i, ∫ ω, ε ω i ∂μ = 0) (β₀ : ℝ) (β : Fin K → ℝ) :
    let est := fun ω => (∑ i ∈ V, response β₀ β x (ε ω) i) / V.card -
      (∑ i ∈ D, response β₀ β x (ε ω) i) / D.card
    ∫ ω, est ω ∂μ = 2 * β j ∧ Var[est; μ] = σ ^ 2 * (1 / D.card + 1 / V.card) := by
  intro est
  have hDV := disjoint_default_variant x j hxD hxV
  have hint : ∀ i, Integrable (fun ω => ε ω i) μ := fun i => (hL2 i).integrable one_le_two
  have hest : est = fun ω => (2 * β j) + ∑ i ∈ D ∪ V,
      (if i ∈ V then (V.card : ℝ)⁻¹ else -(D.card : ℝ)⁻¹) * ε ω i := by
    funext ω
    have h := diff_means_eq hDV hD hV (β₀ - ∑ k, β k) (β₀ + (2 * β j - ∑ k, β k))
      (response β₀ β x (ε ω)) (ε ω)
      (fun i hi => by
        simp only [response]
        rw [Finset.sum_congr rfl fun k _ => by rw [hxD i hi k]]
        simp only [mul_neg, mul_one, Finset.sum_neg_distrib]
        ring)
      (fun i hi => by
        simp only [response]
        rw [Finset.sum_congr rfl fun k _ => by rw [hxV i hi k], sum_mul_ite_one_neg_one])
    rw [show (β₀ + (2 * β j - ∑ k, β k)) - (β₀ - ∑ k, β k) = 2 * β j by ring] at h
    exact h
  rw [hest]
  refine ⟨integral_affine hint hmean _ _ _, ?_⟩
  rw [variance_affine σ hL2 hcov, sum_sq_weights hDV hD hV]

/-- **For $K$ components and real numbers $n_0 > 0$ and $n_1 > 0$,
$(1/n_0 + 1/n_1)(n_0 + K n_1) \ge (1 + \sqrt K)^2$, with equality exactly when
$n_0 = \sqrt K\, n_1$, and the product is $2(K + 1)$ for $n_0 = n_1$.** Let $K$ be a natural
number and $n_0 > 0$, $n_1 > 0$ real numbers. Then:

1. $(1 + \sqrt K)^2 \le (1/n_0 + 1/n_1)(n_0 + K n_1)$;
2. equality holds in item 1 if and only if $n_0 = \sqrt K\, n_1$;
3. $(1/n_1 + 1/n_1)(n_1 + K n_1) = 2(K + 1)$.

For whole numbers $n_0$ of default runs and $n_1$ of runs of each of $K$ variants that change one
component each, with uncorrelated noises of variance $\sigma^2$, $\sigma^2 (1/n_0 + 1/n_1)$ is the
variance of the difference of the means of a variant and of the default, and $n_0 + K n_1$ is the
number of runs.

Source: for $K \ge 1$, items 1 and 2 are the square-root rule of C. W. Dunnett, *A multiple
comparison procedure for comparing several treatments with a control*, Journal of the American
Statistical Association 50 (1955) (not read; unverified): $\sqrt K$ times as many runs of the
control as of each treatment give the least variance $\sigma^2(1/n_0 + 1/n_1)$ of each
treatment-minus-control comparison for a given number $n_0 + K n_1$ of runs. Derived here: the case
$K = 0$ of items 1 and 2, in which equality never holds, and item 3, with their proofs. -/
theorem best_split (K : ℕ) {n₀ n₁ : ℝ} (h₀ : 0 < n₀) (h₁ : 0 < n₁) :
    (1 + √K) ^ 2 ≤ (1 / n₀ + 1 / n₁) * (n₀ + K * n₁) ∧
      ((1 / n₀ + 1 / n₁) * (n₀ + K * n₁) = (1 + √K) ^ 2 ↔ n₀ = √K * n₁) ∧
      (1 / n₁ + 1 / n₁) * (n₁ + K * n₁) = 2 * (K + 1) := by
  have hK : (√K) ^ 2 = K := Real.sq_sqrt (Nat.cast_nonneg K)
  have key : (1 / n₀ + 1 / n₁) * (n₀ + K * n₁) =
      (1 + √K) ^ 2 + (n₀ - √K * n₁) ^ 2 / (n₀ * n₁) := by
    field_simp
    ring_nf
    simp only [hK]
  have hpos : 0 < n₀ * n₁ := mul_pos h₀ h₁
  refine ⟨?_, ?_, ?_⟩
  · rw [key]
    have : 0 ≤ (n₀ - √K * n₁) ^ 2 / (n₀ * n₁) := div_nonneg (sq_nonneg _) hpos.le
    linarith
  · rw [key]
    constructor
    · intro h
      have h0 : (n₀ - √K * n₁) ^ 2 / (n₀ * n₁) = 0 := by linarith
      rw [div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
        linarith
      · exact absurd h0 hpos.ne'
    · intro h
      rw [h, sub_self]
      simp
  · field_simp
    ring

/-- **In the additive linear model $y_i = \beta_0 + \sum_k \beta_k x_{ik} + \varepsilon_i$ with
fixed settings and uncorrelated noises of mean $0$ and variance $\sigma^2$, if component $j$ takes
the values $\pm 1$, is on in half of the $N \ge 1$ runs and is orthogonal to every other component,
the on-minus-off difference of means is $(2/N) \sum_i x_{ij} y_i$, unbiased for $2\beta_j$ with
variance $4\sigma^2/N$.** Let the components $k = 1, \dots, K$ have in run $i$ the settings
$x_{ik}$, chosen before the runs, and let the result of run $i$ be $y_i = \beta_0 + \sum_k \beta_k
x_{ik} + \varepsilon_i$, where $\beta_0, \beta_1, \dots, \beta_K$ are real numbers and the noises
$\varepsilon_i$ are random variables on a probability space with finite second moments, mean $0$,
variance $\sigma^2$ and covariance $0$ for two different runs. Let the set of runs be finite with $N
\ge 1$ elements, and let component $j$ be balanced: $x_{ij} \in \{-1, 1\}$ for every run, $\sum_i
x_{ij} = 0$, and $\sum_i x_{ij} x_{ik} = 0$ for every component $k \ne j$. The other components need
not themselves be balanced or mutually orthogonal. Let $P$ and $M$ be the sets of runs with
$x_{ij} = 1$ and $x_{ij} = -1$, and $$E = \frac{1}{|P|} \sum_{i \in P} y_i - \frac{1}{|M|} \sum_{i
\in M} y_i.$$ Then:

1. $2|P| = N$ and $2|M| = N$;
2. $E = (2/N) \sum_i x_{ij} y_i$;
3. the mean of $E$ is $2\beta_j$;
4. the variance of $E$ is $4\sigma^2/N$.

Source: When every component is balanced, the estimate is twice the least-squares estimate of
$\beta_j$ (not formalized), and item 4 is then known from weighing designs. For a full-column-rank
chemical-balance design with coefficients $-1$, $0$ and $1$, the least-squares estimate of each
weight from $N$ weighings has variance at least $\sigma^2/N$, reached when the columns are $\pm 1$
and orthogonal: H. Hotelling, *Some improvements in weighing and other experimental techniques*,
Annals of Mathematical Statistics 15 (1944) (not read; unverified). Here the intercept $\beta_0$ is
a weight with the coefficient $1$ in every run, and the factor $4$ comes from the effect $2\beta_j$,
twice a coefficient. The advantages of factorial experiments over varying one factor at a time are
discussed in R. A. Fisher, *The Design of Experiments*, Oliver and Boyd, 1935 (not read;
unverified). Derived here: items 1 to 3, and item 4 when only component $j$ is required to be
balanced, with their proofs. -/
theorem all_at_once [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    [DecidableEq ι] [Nonempty ι]
    (x : ι → Fin K → ℝ) (j : Fin K) (hj : IsBalancedComponent x j)
    {ε : Ω → ι → ℝ} (σ : ℝ) (hL2 : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hcov : ∀ i i', cov[fun ω => ε ω i, fun ω => ε ω i'; μ] = if i = i' then σ ^ 2 else 0)
    (hmean : ∀ i, ∫ ω, ε ω i ∂μ = 0) (β₀ : ℝ) (β : Fin K → ℝ) :
    let P := univ.filter fun i => x i j = 1
    let M := univ.filter fun i => x i j = -1
    let N := (Fintype.card ι : ℝ)
    let est := fun ω => (∑ i ∈ P, response β₀ β x (ε ω) i) / P.card -
      (∑ i ∈ M, response β₀ β x (ε ω) i) / M.card
    2 * (P.card : ℝ) = N ∧ 2 * (M.card : ℝ) = N ∧
      (∀ ω, est ω = 2 / N * ∑ i, x i j * response β₀ β x (ε ω) i) ∧
      ∫ ω, est ω ∂μ = 2 * β j ∧ Var[est; μ] = 4 * σ ^ 2 / N := by
  intro P M N est
  have hint : ∀ i, Integrable (fun ω => ε ω i) μ := fun i => (hL2 i).integrable one_le_two
  have hpm := hj.1
  have hMeq : univ.filter (fun i => ¬ x i j = 1) = M := by
    ext i
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rcases hpm i with h' | h'
      · exact absurd h' h
      · exact h'
    · intro h
      rw [h]
      norm_num
  have hsplit : ∀ f : ι → ℝ, ∑ i, x i j * f i = ∑ i ∈ P, f i - ∑ i ∈ M, f i := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => x i j = 1), hMeq]
    have hPs : ∑ i ∈ P, x i j * f i = ∑ i ∈ P, f i :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, one_mul]
    have hMs : ∑ i ∈ M, x i j * f i = -∑ i ∈ M, f i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; ring
    change ∑ i ∈ P, x i j * f i + ∑ i ∈ M, x i j * f i = _
    rw [hPs, hMs]
    ring
  have hcard : (P.card : ℝ) + M.card = N := by
    have h := Finset.card_filter_add_card_filter_not (s := univ) (fun i => x i j = 1)
    rw [hMeq, Finset.card_univ] at h
    have h' : P.card + M.card = Fintype.card ι := h
    change (P.card : ℝ) + M.card = (Fintype.card ι : ℝ)
    exact_mod_cast h'
  have hdiff : (P.card : ℝ) - M.card = 0 := by
    have h := hsplit fun _ => 1
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [← h]
    exact hj.2.1
  have hP : 2 * (P.card : ℝ) = N := by linarith
  have hM : 2 * (M.card : ℝ) = N := by linarith
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hPc : (P.card : ℝ) = N / 2 := by linarith
  have hMc : (M.card : ℝ) = N / 2 := by linarith
  have hlin : ∀ ω, est ω = 2 / N * ∑ i, x i j * response β₀ β x (ε ω) i := by
    intro ω
    change (∑ i ∈ P, response β₀ β x (ε ω) i) / P.card -
      (∑ i ∈ M, response β₀ β x (ε ω) i) / M.card = _
    rw [hsplit, hPc, hMc]
    field_simp
  have hest : est = fun ω => 2 * β j + ∑ i, (2 / N * x i j) * ε ω i := by
    funext ω
    rw [hlin, sum_mul_response_balanced hj, mul_add, Finset.mul_sum]
    change 2 / N * (N * β j) + _ = _
    congr 1
    · field_simp
    · exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hP, hM, hlin, ?_, ?_⟩
  · rw [hest]
    exact integral_affine hint hmean _ _ _
  · rw [hest, variance_affine σ hL2 hcov]
    have : ∑ i, (2 / N * x i j) ^ 2 = 4 / N := by
      have h1 : ∀ i, (2 / N * x i j) ^ 2 = 4 / N ^ 2 := by
        intro i
        rcases hpm i with h | h <;> rw [h] <;> ring
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      change N * (4 / N ^ 2) = 4 / N
      field_simp
    rw [this]
    ring

/-- **In the linear model $y_i = \beta_0 + \sum_k \beta_k x_{ik} + \varepsilon_i$ with $N$ runs,
fixed settings in $[-1, 1]$ and uncorrelated noises of mean $0$ and variance $\sigma^2$, every
linear estimate of $2\beta_j$ unbiased for all coefficients has variance at least $4\sigma^2/N$; for
$\sigma \ne 0$ equality holds exactly when component $j$ takes the values $\pm 1$, is on in half of
the runs and is orthogonal to the other components, and the weights are $2x_{ij}/N$.** Let the
components $k = 1, \dots, K$ have in run $i$ the settings $x_{ik}$, chosen before the runs, and let
the result of run $i$ be $y_i = \beta_0 + \sum_k \beta_k x_{ik} + \varepsilon_i$, where $\beta_0,
\beta_1, \dots, \beta_K$ are real numbers and the noises $\varepsilon_i$ are random variables on a
probability space with finite second moments, mean $0$, variance $\sigma^2$ and covariance $0$ for
two different runs. Let the set of runs be finite with $N$ elements, let $|x_{ik}| \le 1$ for all
runs and components, and let $w_i$ be real weights such that the mean of $\sum_i w_i y_i$ is
$2\beta_j$ for all real $\beta_0, \beta_1, \dots, \beta_K$. Then, for all $\beta_0, \dots, \beta_K$:

1. the variance of $\sum_i w_i y_i$ is $\sigma^2 \sum_i w_i^2$;
2. this variance is at least $4\sigma^2/N$;
3. if $\sigma \ne 0$, it equals $4\sigma^2/N$ if and only if component $j$ is balanced,
   $x_{ij} \in \{-1, 1\}$ for every run, $\sum_i x_{ij} = 0$ and $\sum_i x_{ij} x_{ik} = 0$ for
   every $k \ne j$, and $w_i = 2 x_{ij}/N$ for every run.

The unbiasedness forces $\sum_i w_i x_{ij} = 2$, so the set of runs is not empty.

Source: The bound in item 2 and a case of attainment in item 3 are known for weighing designs: for a
full-column-rank chemical-balance design with coefficients $-1$, $0$ and $1$, the least-squares
estimate of each weight from $N$ weighings has variance at least $\sigma^2/N$, reached when the
columns are $\pm 1$ and orthogonal: H. Hotelling, *Some improvements in weighing and other
experimental techniques*, Annals of Mathematical Statistics 15 (1944) (not read; unverified). Here
the intercept $\beta_0$ is a weight with the coefficient $1$ in every run, and the factor $4$ comes
from the effect $2\beta_j$, twice a coefficient. For designs whose matrix $X$, with a first column
of ones and the columns $x_{\cdot k}$, has $X^\top X$ invertible, the bound of item 2 also follows
from the Gauss–Markov theorem, C. F. Gauss, *Theoria combinationis observationum erroribus minimis
obnoxiae* (1823); A. C. Aitken, “On Least Squares and Linear Combination of Observations,”
*Proceedings of the Royal Society of Edinburgh* 55 (1936), 42–48, DOI 10.1017/S0370164600014346 (not
read; unverified), which bounds the variance below by $4\sigma^2 ((X^\top X)^{-1})_{jj}$, together
with $((X^\top X)^{-1})_{jj} \ge 1/(X^\top X)_{jj} \ge 1/N$. Derived here: item 1; the bound of item
2 for settings in $[-1, 1]$ and every unbiased linear estimate, also when $X^\top X$ is not
invertible; and the description of the cases of equality in item 3; with their proofs. -/
theorem four_sigma_sq_div_card_le_variance [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] (x : ι → Fin K → ℝ)
    (hx : ∀ i k, |x i k| ≤ 1) (j : Fin K)
    {ε : Ω → ι → ℝ} (σ : ℝ) (hL2 : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hcov : ∀ i i', cov[fun ω => ε ω i, fun ω => ε ω i'; μ] = if i = i' then σ ^ 2 else 0)
    (hmean : ∀ i, ∫ ω, ε ω i ∂μ = 0) (w : ι → ℝ)
    (hunb : ∀ (β₀ : ℝ) (β : Fin K → ℝ),
      ∫ ω, ∑ i, w i * response β₀ β x (ε ω) i ∂μ = 2 * β j)
    (β₀ : ℝ) (β : Fin K → ℝ) :
    let N := (Fintype.card ι : ℝ)
    let est := fun ω => ∑ i, w i * response β₀ β x (ε ω) i
    Var[est; μ] = σ ^ 2 * ∑ i, w i ^ 2 ∧ 4 * σ ^ 2 / N ≤ Var[est; μ] ∧
      (σ ≠ 0 → (Var[est; μ] = 4 * σ ^ 2 / N ↔
        IsBalancedComponent x j ∧ ∀ i, w i = 2 * x i j / N)) := by
  intro N est
  have hint : ∀ i, Integrable (fun ω => ε ω i) μ := fun i => (hL2 i).integrable one_le_two
  have hmeanest : ∀ (b₀ : ℝ) (b : Fin K → ℝ), ∫ ω, ∑ i, w i * response b₀ b x (ε ω) i ∂μ =
      b₀ * ∑ i, w i + ∑ k, b k * ∑ i, w i * x i k := by
    intro b₀ b
    simp_rw [sum_mul_response]
    exact integral_affine hint hmean univ _ w
  have hS : ∀ k, ∑ i, w i * x i k = if k = j then 2 else 0 := by
    intro k
    have h := (hmeanest 0 (fun l => if l = k then 1 else 0)).symm.trans
      (hunb 0 (fun l => if l = k then 1 else 0))
    simp only [zero_mul, zero_add, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h
    rw [h]
    by_cases hk : k = j
    · subst hk; simp
    · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk, mul_zero]
  have hW : ∑ i, w i = 0 := by
    have h := (hmeanest 1 0).symm.trans (hunb 1 0)
    simpa using h
  have hvar : Var[est; μ] = σ ^ 2 * ∑ i, w i ^ 2 := by
    have : est = fun ω => (β₀ * ∑ i, w i + ∑ k, β k * ∑ i, w i * x i k) +
        ∑ i, w i * ε ω i := by
      funext ω
      exact sum_mul_response w β₀ β x (ε ω)
    rw [this]
    exact variance_affine σ hL2 hcov univ _ w
  have hSj : ∑ i, w i * x i j = 2 := by simpa using hS j
  have hle : ∀ i, w i * x i j ≤ |w i| := fun i =>
    calc w i * x i j ≤ |w i * x i j| := le_abs_self _
      _ = |w i| * |x i j| := abs_mul _ _
      _ ≤ |w i| * 1 := mul_le_mul_of_nonneg_left (hx i j) (abs_nonneg _)
      _ = |w i| := mul_one _
  have habs : 2 ≤ ∑ i, |w i| := hSj ▸ Finset.sum_le_sum fun i _ => hle i
  have hCS : (∑ i, |w i|) ^ 2 ≤ N * ∑ i, w i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |w i|)
    simpa only [sq_abs, Finset.card_univ] using this
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hSj
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : 4 / N ≤ ∑ i, w i ^ 2 := by
    rw [div_le_iff₀ hNpos]
    nlinarith [habs, hCS]
  refine ⟨hvar, ?_, fun hσ => ?_⟩
  · rw [hvar]
    calc 4 * σ ^ 2 / N = σ ^ 2 * (4 / N) := by ring
      _ ≤ σ ^ 2 * ∑ i, w i ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg σ)
  rw [hvar]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  constructor
  · intro heq
    have hsumsq : ∑ i, w i ^ 2 = 4 / N := by
      have : σ ^ 2 * ∑ i, w i ^ 2 = σ ^ 2 * (4 / N) := by rw [heq]; ring
      exact mul_left_cancel₀ hσ2 this
    have habs2 : ∑ i, |w i| = 2 := by
      have h4 : (∑ i, |w i|) ^ 2 ≤ 4 := by
        rw [hsumsq, mul_div_cancel₀ _ hNpos.ne'] at hCS
        exact hCS
      nlinarith [habs]
    have hzero : ∑ i, (|w i| - 2 / N) ^ 2 = 0 := by
      have e1 : ∑ i, (|w i| - 2 / N) ^ 2 =
          ∑ i, w i ^ 2 - 4 / N * ∑ i, |w i| + N * (2 / N) ^ 2 := by
        have : ∀ i, (|w i| - 2 / N) ^ 2 = w i ^ 2 - 4 / N * |w i| + (2 / N) ^ 2 := by
          intro i
          rw [sub_sq, sq_abs]
          ring
        rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      rw [e1, hsumsq, habs2]
      field_simp
      ring
    have hwabs : ∀ i, |w i| = 2 / N := by
      intro i
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (|w i| - 2 / N)).mp
        hzero i (Finset.mem_univ i)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      linarith
    have hwx : ∀ i, w i * x i j = |w i| := by
      have hsum0 : ∑ i, (|w i| - w i * x i j) = 0 := by
        rw [Finset.sum_sub_distrib, habs2, hSj, sub_self]
      intro i
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hle i)).mp
        hsum0 i (Finset.mem_univ i)
      linarith
    have hxpm : ∀ i, x i j = 1 ∨ x i j = -1 := by
      intro i
      have hwpos : 0 < |w i| := by rw [hwabs i]; positivity
      have h1 : |w i| * |x i j| = |w i| * 1 := by rw [← abs_mul, hwx i, abs_abs, mul_one]
      have h2 : |x i j| = 1 := mul_left_cancel₀ hwpos.ne' h1
      rcases abs_eq zero_le_one |>.mp h2 with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hw : ∀ i, w i = 2 * x i j / N := by
      intro i
      have hx2 : x i j * x i j = 1 := by rcases hxpm i with h | h <;> rw [h] <;> norm_num
      calc w i = w i * (x i j * x i j) := by rw [hx2, mul_one]
        _ = (w i * x i j) * x i j := by ring
        _ = 2 * x i j / N := by rw [hwx i, hwabs i]; ring
    have h2N : (2 / N : ℝ) ≠ 0 := div_ne_zero two_ne_zero hNpos.ne'
    have hrewrite : ∀ f : ι → ℝ, ∑ i, w i * f i = 2 / N * ∑ i, x i j * f i := by
      intro f
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hw i]; ring
    refine ⟨⟨hxpm, ?_, fun k hk => ?_⟩, hw⟩
    · have h := hrewrite fun _ => 1
      simp only [mul_one] at h
      rw [hW] at h
      exact (mul_eq_zero.mp h.symm).resolve_left h2N
    · have h := hrewrite fun i => x i k
      rw [hS k, ite_eq_right hk] at h
      exact (mul_eq_zero.mp h.symm).resolve_left h2N
  · rintro ⟨⟨hxpm, -, -⟩, hw⟩
    have : ∑ i, w i ^ 2 = 4 / N := by
      have h1 : ∀ i, w i ^ 2 = 4 / N ^ 2 := by
        intro i
        rw [hw i]
        rcases hxpm i with h | h <;> rw [h] <;> ring
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      change N * (4 / N ^ 2) = 4 / N
      field_simp
    rw [this]
    ring

/-- **With an interaction $\gamma x_{ia} x_{ib}$ between two components $a \ne b$ and noises of mean
$0$, the one-at-a-time estimate for $a$ has mean $2\beta_a - 2\gamma$, while for a component $c$
that takes the values $\pm 1$, is on in half of the $N \ge 1$ runs and is orthogonal to the others,
the balanced estimate $(2/N) \sum_i x_{ic} y_i$ has mean
$2\beta_c + (2\gamma/N) \sum_i x_{ic} x_{ia} x_{ib}$, which is $2\beta_a$ for $c = a$ when the
settings of $b$ sum to $0$.** Let the components $k = 1, \dots, K$ have in run $i$ the settings
$x_{ik}$, chosen before the runs, let $a \ne b$ be two components and let the result of run $i$ be
$$y_i = \beta_0 + \sum_k \beta_k x_{ik} + \gamma x_{ia} x_{ib} + \varepsilon_i,$$
where $\beta_0, \beta_1, \dots, \beta_K$ and $\gamma$ are real numbers and the noises
$\varepsilon_i$ are integrable random variables on a probability space with mean $0$. The set of
runs is finite with $N$ elements.

1. For every nonempty set $D$ of runs in which every component is off, $x_{ik} = -1$ for all $k$,
   and every nonempty set $V$ of runs in which only $a$ is on, $x_{ia} = 1$ and $x_{ik} = -1$ for
   $k \ne a$, the mean of $\frac{1}{|V|} \sum_{i \in V} y_i - \frac{1}{|D|} \sum_{i \in D} y_i$
   is $2\beta_a - 2\gamma$.
2. If $N \ge 1$ and component $c$ is balanced, $x_{ic} \in \{-1, 1\}$ for every run,
   $\sum_i x_{ic} = 0$ and $\sum_i x_{ic} x_{ik} = 0$ for every $k \ne c$, then the mean of
   $(2/N) \sum_i x_{ic} y_i$ is $2\beta_c + (2\gamma/N) \sum_i x_{ic} x_{ia} x_{ib}$.
3. If $N \ge 1$, component $a$ is balanced and $\sum_i x_{ib} = 0$, then the mean of
   $(2/N) \sum_i x_{ia} y_i$ is $2\beta_a$.

Source: derived here: items 1 to 3, with their proofs. Interactions between the factors of factorial
experiments are discussed in R. A. Fisher, *The Design of Experiments*, Oliver and Boyd, 1935 (not
read; unverified). -/
theorem with_interaction [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    (a b : Fin K) (hab : a ≠ b) {ε : Ω → ι → ℝ}
    (hint : ∀ i, Integrable (fun ω => ε ω i) μ) (hmean : ∀ i, ∫ ω, ε ω i ∂μ = 0)
    (β₀ : ℝ) (β : Fin K → ℝ) (γ : ℝ) :
    (∀ (x : ι → Fin K → ℝ) (D V : Finset ι), D.Nonempty → V.Nonempty →
      (∀ i ∈ D, ∀ k, x i k = -1) → (∀ i ∈ V, ∀ k, x i k = if k = a then 1 else -1) →
      ∫ ω, ((∑ i ∈ V, (response β₀ β x (ε ω) i + γ * x i a * x i b)) / V.card -
        (∑ i ∈ D, (response β₀ β x (ε ω) i + γ * x i a * x i b)) / D.card) ∂μ =
        2 * β a - 2 * γ) ∧
    (∀ (x : ι → Fin K → ℝ) (c : Fin K), Nonempty ι → IsBalancedComponent x c →
      ∫ ω, 2 / (Fintype.card ι : ℝ) *
          ∑ i, x i c * (response β₀ β x (ε ω) i + γ * x i a * x i b) ∂μ =
        2 * β c + 2 * γ / (Fintype.card ι : ℝ) * ∑ i, x i c * x i a * x i b) ∧
    (∀ x : ι → Fin K → ℝ, Nonempty ι → IsBalancedComponent x a → ∑ i, x i b = 0 →
      ∫ ω, 2 / (Fintype.card ι : ℝ) *
          ∑ i, x i a * (response β₀ β x (ε ω) i + γ * x i a * x i b) ∂μ = 2 * β a) := by
  classical
  have part2 : ∀ (x : ι → Fin K → ℝ) (c : Fin K), Nonempty ι → IsBalancedComponent x c →
      ∫ ω, 2 / (Fintype.card ι : ℝ) *
          ∑ i, x i c * (response β₀ β x (ε ω) i + γ * x i a * x i b) ∂μ =
        2 * β c + 2 * γ / (Fintype.card ι : ℝ) * ∑ i, x i c * x i a * x i b := by
    intro x c hne hc
    have hNpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have h : ∀ ω, 2 / (Fintype.card ι : ℝ) *
        ∑ i, x i c * (response β₀ β x (ε ω) i + γ * x i a * x i b) =
        (2 * β c + 2 * γ / (Fintype.card ι : ℝ) * ∑ i, x i c * x i a * x i b) +
          ∑ i, (2 / (Fintype.card ι : ℝ) * x i c) * ε ω i := by
      intro ω
      simp only [mul_add, Finset.sum_add_distrib]
      rw [sum_mul_response_balanced hc]
      have e1 : ∑ i, x i c * (γ * x i a * x i b) = γ * ∑ i, x i c * x i a * x i b := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have e2 : ∑ i, (2 / (Fintype.card ι : ℝ) * x i c) * ε ω i =
          2 / (Fintype.card ι : ℝ) * ∑ i, x i c * ε ω i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1, e2]
      field_simp
      ring
    simp_rw [h]
    exact integral_affine hint hmean univ _ _
  refine ⟨?_, part2, ?_⟩
  · intro x D V hD hV hxD hxV
    have hDV := disjoint_default_variant x a hxD hxV
    have h : ∀ ω, (∑ i ∈ V, (response β₀ β x (ε ω) i + γ * x i a * x i b)) / V.card -
        (∑ i ∈ D, (response β₀ β x (ε ω) i + γ * x i a * x i b)) / D.card =
        (2 * β a - 2 * γ) + ∑ i ∈ D ∪ V,
          (if i ∈ V then (V.card : ℝ)⁻¹ else -(D.card : ℝ)⁻¹) * ε ω i := by
      intro ω
      have h := diff_means_eq hDV hD hV (β₀ - ∑ k, β k + γ) (β₀ + (2 * β a - ∑ k, β k) - γ)
        (fun i => response β₀ β x (ε ω) i + γ * x i a * x i b) (ε ω)
        (fun i hi => by
          simp only [response]
          rw [Finset.sum_congr rfl fun k _ => by rw [hxD i hi k], hxD i hi a, hxD i hi b]
          simp only [mul_neg, mul_one, Finset.sum_neg_distrib]
          ring)
        (fun i hi => by
          simp only [response]
          rw [Finset.sum_congr rfl fun k _ => by rw [hxV i hi k], sum_mul_ite_one_neg_one,
            hxV i hi a, hxV i hi b, ite_eq_left rfl, ite_eq_right (Ne.symm hab)]
          ring)
      rw [show (β₀ + (2 * β a - ∑ k, β k) - γ) - (β₀ - ∑ k, β k + γ) = 2 * β a - 2 * γ by
        ring] at h
      exact h
    simp_rw [h]
    exact integral_affine hint hmean _ _ _
  · intro x hne ha hb
    rw [part2 x a hne ha]
    have : ∑ i, x i a * x i a * x i b = 0 := by
      rw [← hb]
      exact Finset.sum_congr rfl fun i _ => by
        rcases ha.1 i with h | h <;> rw [h] <;> ring
    rw [this, mul_zero, add_zero]

/-- **For natural numbers $m$ and $K$ with $K + 1 \le 2^m$, the $2^m$ runs given by the on–off
patterns of $m$ factors carry settings of $K$ components that all take the values $\pm 1$, are on
in half of the runs and are orthogonal to each other.** Take as runs the $2^m$ maps $v$ from
$\{1, \dots, m\}$ to $\{\text{false}, \text{true}\}$. There are real settings $x_{vk}$ of the
components $k = 1, \dots, K$ such that, for every component $k$, $x_{vk} \in \{-1, 1\}$ for every
run $v$, $\sum_v x_{vk} = 0$, and $\sum_v x_{vk} x_{vl} = 0$ for every component $l \ne k$.

Source: for $2^m$ runs, $2^m - 1$ such columns are those of the Hadamard matrices of order $2^m$ of
J. J. Sylvester, *Thoughts on inverse orthogonal matrices, simultaneous sign-successions, and
tessellated pavements in two or more colours*, Philosophical Magazine 34 (1867) (not read;
unverified), without the column of ones; two-level designs with balanced and orthogonal columns $\pm
1$ for up to $N - 1$ factors in $N$ runs, for the multiples $N$ of $4$ up to $100$ other than $92$,
are those of R. L. Plackett and J. P. Burman, *The design of optimum multifactorial experiments*,
Biometrika 33 (1946) (not read; unverified). The statement also follows, with real entries and
without the row of index $0$, which is all ones, from the orthogonality of the rows of the sign
matrix $((-1)^{s \cdot v})$ indexed by $\{0, 1\}^m$, by orthogonality of the parity characters: E.
Bernstein and U. Vazirani, *Quantum complexity theory*, SIAM J. Comput. 26 (1997), 1411–1473,
Section 8.4 (not read; unverified) (not formalized). The proof uses the columns and the Gram
identity of the full two-level factorial design. -/
theorem exists_balanced_design (m : ℕ) (hK : K + 1 ≤ 2 ^ m) :
    ∃ x : (Fin m → Bool) → Fin K → ℝ, ∀ k, IsBalancedComponent x k := by
  classical
  have hcard : K ≤ Fintype.card {T : Finset (Fin m) // T ≠ ∅} := by
    have h1 : Fintype.card {T : Finset (Fin m) // ¬ T = ∅} =
        Fintype.card (Finset (Fin m)) - Fintype.card {T : Finset (Fin m) // T = ∅} :=
      Fintype.card_subtype_compl _
    rw [Fintype.card_subtype_eq, Fintype.card_finset, Fintype.card_fin] at h1
    change K ≤ Fintype.card {T : Finset (Fin m) // ¬ T = ∅}
    omega
  let e : Fin K ↪ {T : Finset (Fin m) // T ≠ ∅} :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin _).symm.toEmbedding
  let X := LinearModel.factorialDesign m 1
  have hgram := (LinearModel.factorial_ols_effects (k := m) (r := 1) one_pos (fun _ => 0)).1
  have hentry : ∀ S T : Finset (Fin m), ∑ v : Fin m → Bool, X (v, 0) S * X (v, 0) T =
      if S = T then (2 : ℝ) ^ m else 0 := by
    intro S T
    have h := congrFun (congrFun hgram S) T
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Fintype.sum_prod_type, Fin.sum_univ_one, Nat.cast_one, one_mul] at h
    exact h
  have hempty : ∀ v, X (v, 0) ∅ = 1 := by
    intro v
    simp [X, LinearModel.factorialDesign]
  have hpm : ∀ v S, X (v, 0) S = 1 ∨ X (v, 0) S = -1 := by
    intro v S
    apply mul_self_eq_one_iff.mp
    simp only [X, LinearModel.factorialDesign, Matrix.of_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by split_ifs <;> norm_num
  refine ⟨fun v k => X (v, 0) (e k).1, fun k => ⟨fun v => hpm v _, ?_, fun l hl => ?_⟩⟩
  · have h := hentry (e k).1 ∅
    rw [ite_eq_right (e k).2] at h
    simpa [hempty] using h
  · have h := hentry (e k).1 (e l).1
    have hne : (e k).1 ≠ (e l).1 := fun h' => hl (e.injective (Subtype.ext h')).symm
    rw [ite_eq_right hne] at h
    exact h

end MathlibExt.Probability.Statistics.OneFactorAtATime
