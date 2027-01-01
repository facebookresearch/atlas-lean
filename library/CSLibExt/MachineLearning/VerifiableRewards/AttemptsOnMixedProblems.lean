/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.PassAtK
import CSLibExt.MachineLearning.Bayesian.BetaBinomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Jensen

/-! # Many attempts on problems of different difficulty

A model solves a problem $x$ with probability $p(x)$ at each independent attempt. After $k$
attempts on every problem of a benchmark, which share of the problems is still unsolved? If one
knows only the mean success rate of one attempt, what can go wrong?

For success probabilities $0 \le p(x) \le 1$ and weights $\omega(x) \ge 0$ of total $1$, let
$f(k) = \sum_x \omega(x) (1 - p(x))^k$. This is the mean, over the attempts, of the share of
problems unsolved after $k$ attempts, and also the probability that a problem drawn with the
weights $\omega$ is still unsolved after $k$ attempts; $1 - f(k)$ is the mean pass@k.

* `unsolvedShare`: the sum $f(k)$.
* `pow_one_sub_mean_le_unsolvedShare`: $f(k) \ge (1 - \bar p)^k$, with
  $\bar p = \sum_x \omega(x) p(x)$ the mean success rate, with equality for $k \ge 2$ exactly when
  all problems of positive weight are equally hard; and $f(k) \le (1 - m)^k$ for every lower bound
  $m$ of their success probabilities.
* `unsolvedShare_sq_le_mul`: $f(k + 1)^2 \le f(k) f(k + 2)$, so the probability $1 - f(k + 1)/f(k)$
  that the next attempt solves a problem still unsolved does not increase as long as $f(k + 1) > 0$,
  and it tends to the success probability of a hardest problem of positive weight when that is below
  $1$.
* `integral_one_sub_pow_beta`: if the success probability has the density $b\, \theta^{b - 1}$ on
  $[0, 1]$, with $b > 0$, the probability that $k$ attempts fail is
  $\prod_{j=1}^{k} j/(b + j) = \Gamma(b + 1) \Gamma(k + 1)/\Gamma(k + 1 + b)$, asymptotically
  $\Gamma(b + 1) k^{-b}$: a power law.

**Reading.** The mean pass rate of a benchmark after $k \ge 2$ attempts is not determined in general
by its pass rate after one attempt: it is at most that of equally hard problems with the same mean,
and smaller when the problems of positive weight are not equally hard. These are statements on
means. For finitely many problems that can all be solved, $f$ decreases at least exponentially. With
the density $b\, \theta^{b - 1}$ it decreases like a power of $k$, because a share $\theta^b$ of the
problems has a success probability at most $\theta$. For $b = 1/2$, four times more attempts
asymptotically halve the unsolved share. Nothing is claimed on which law real benchmarks follow, or
on dependence between attempts.

## References

* M. Chen et al., *Evaluating large language models trained on code*, arXiv:2107.03374, 2021,
  Section 2.1 (not read; unverified)
* B. Brown, J. Juravsky, R. Ehrlich, R. Clark, Q. V. Le, C. Ré and A. Mirhoseini, *Large Language
  Monkeys: Scaling Inference Compute with Repeated Sampling*, 2024 (not read; unverified)
* K. P. Murphy, *Probabilistic Machine Learning: An Introduction*, MIT Press, 2022, Chapter 4
  (the beta-binomial model) (not read; unverified)
* C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §2.1.1 (not read;
  unverified)
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory

namespace Cslib.MachineLearning.VerifiableRewards.AttemptsOnMixedProblems

variable {X : Type*} [Fintype X]

/-- **Mean share of problems unsolved after $k$ attempts.** Let $X$ be a finite set of problems,
and $\omega$ and $p$ real functions on $X$. The sum is
$$f(k) = \sum_x \omega(x) (1 - p(x))^k.$$
When $\omega \ge 0$ has total $1$ and $0 \le p \le 1$, with $p(x)$ the probability that one attempt
solves the problem $x$, it is the mean of the share of problems, weighted by $\omega$, that are
unsolved after $k$ independent attempts on every problem, and the probability that a problem drawn
with the weights $\omega$ is unsolved after $k$ attempts.

Source: introduced here as notation; for success probabilities, $1 - f(k)$ is the mean pass@k of M.
Chen et al., *Evaluating large language models trained on code*, arXiv:2107.03374, 2021, Section 2.1
(not read; unverified). The share of problems solved by repeated sampling from language models, as a
function of the number of attempts, is the subject of B. Brown, J. Juravsky, R. Ehrlich, R. Clark,
Q. V. Le, C. Ré and A. Mirhoseini, *Large Language Monkeys: Scaling Inference Compute with Repeated
Sampling*, 2024 (not read; unverified). -/
noncomputable def unsolvedShare (ω p : X → ℝ) (k : ℕ) : ℝ :=
  ∑ x, ω x * (1 - p x) ^ k

/-- **For weights $\omega \ge 0$ of total $1$ and numbers $p(x) \le 1$, the sum $f(k) = \sum_x
\omega(x) (1 - p(x))^k$, for success probabilities the mean share of problems unsolved after $k$
attempts, is at least $(1 - \bar p)^k$ with $\bar p = \sum_x \omega(x) p(x)$, with equality for $k
\ge 2$ if and only if $p$ is the same on all problems of positive weight; and it is at most $(1 -
m)^k$ for every lower bound $m$ of $p$ on the problems of positive weight.** Let $X$ be a finite set
of problems, $\omega(x) \ge 0$ weights with $\sum_x \omega(x) = 1$, $p(x) \le 1$ real numbers, and
$f(k) = \sum_x \omega(x) (1 - p(x))^k$. When the $p(x)$ are success probabilities in $[0, 1]$,
$f(k)$ is the mean share of problems, weighted by $\omega$, that are unsolved after $k$ independent
attempts on every problem. Let $\bar p = \sum_x \omega(x) p(x)$ and let $\mathrm{pass@}k(q) = 1 -
(1 - q)^k$. Then:

1. $1 - f(k) = \sum_x \omega(x)\, \mathrm{pass@}k(p(x))$;
2. $(1 - \bar p)^k \le f(k)$;
3. for $k \ge 2$, $(1 - \bar p)^k = f(k)$ if and only if $p(x) = p(y)$ whenever $\omega(x) > 0$ and
   $\omega(y) > 0$;
4. if $m \le p(x)$ whenever $\omega(x) > 0$, then $f(k) \le (1 - m)^k$;
5. if $p(x) > 0$ whenever $\omega(x) > 0$, then there is $m > 0$ with $f(j) \le (1 - m)^j$ for every
   $j$.

Source: derived here, except that for $n \ge 1$, $X = \{0, \dots, n\}$, the binomial weights
$\omega(c) = \binom nc q^c (1 - q)^{n - c}$ with $0 \le q \le 1$, and $p(c) = c/n$, items 2 and 3
give the bias of the plug-in estimate of pass@k from $n$ attempts: M. Chen et al., *Evaluating large
language models trained on code*, arXiv:2107.03374, 2021, Section 2.1 (not read; unverified), which
notes that this estimate is biased. -/
theorem pow_one_sub_mean_le_unsolvedShare {ω p : X → ℝ} (hω0 : ∀ x, 0 ≤ ω x)
    (hω1 : ∑ x, ω x = 1) (hp1 : ∀ x, p x ≤ 1) (k : ℕ) :
    1 - unsolvedShare ω p k = ∑ x, ω x * passAtK k (p x) ∧
    (1 - ∑ x, ω x * p x) ^ k ≤ unsolvedShare ω p k ∧
    (2 ≤ k → ((1 - ∑ x, ω x * p x) ^ k = unsolvedShare ω p k ↔
      ∀ x y, 0 < ω x → 0 < ω y → p x = p y)) ∧
    (∀ m, (∀ x, 0 < ω x → m ≤ p x) → unsolvedShare ω p k ≤ (1 - m) ^ k) ∧
    ((∀ x, 0 < ω x → 0 < p x) → ∃ m > 0, ∀ j, unsolvedShare ω p j ≤ (1 - m) ^ j) := by
  -- The mean of `1 - p` is one minus the mean of `p`.
  have hmean : ∑ x, ω x • (1 - p x) = 1 - ∑ x, ω x * p x := by
    simp only [smul_eq_mul, mul_sub, mul_one, sum_sub_distrib, hω1]
  have hmem : ∀ x ∈ (univ : Finset X), 1 - p x ∈ Set.Ici (0 : ℝ) :=
    fun x _ ↦ Set.mem_Ici.2 (sub_nonneg.2 (hp1 x))
  have hshare : ∀ j, unsolvedShare ω p j = ∑ x, ω x • (fun t : ℝ ↦ t ^ j) (1 - p x) :=
    fun j ↦ rfl
  -- An upper bound from a lower bound on the success probabilities.
  have hup : ∀ m, (∀ x, 0 < ω x → m ≤ p x) → ∀ j, unsolvedShare ω p j ≤ (1 - m) ^ j := by
    intro m hm j
    calc unsolvedShare ω p j ≤ ∑ x, ω x * (1 - m) ^ j := by
          refine sum_le_sum fun x _ ↦ ?_
          rcases (hω0 x).eq_or_lt with h | h
          · rw [← h, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.2 (hp1 x))
              (by linarith [hm x h]) j) h.le
      _ = (1 - m) ^ j := by rw [← sum_mul, hω1, one_mul]
  refine ⟨?_, ?_, fun hk ↦ ?_, fun m hm ↦ hup m hm k, fun hpos ↦ ?_⟩
  · simp only [unsolvedShare, passAtK, mul_sub, mul_one, sum_sub_distrib, hω1]
  · rw [← hmean, hshare]
    exact (convexOn_pow k).map_sum_le (fun x _ ↦ hω0 x) hω1 hmem
  · rw [← hmean, hshare,
      (strictConvexOn_pow hk).map_sum_eq_iff_of_nonneg (fun x _ ↦ hω0 x) hω1 hmem]
    constructor
    · intro h x y hx hy
      have := h (mem_univ x) hx.ne' (mem_univ y) hy.ne'
      linarith
    · intro h x _ hx y _ hy
      rw [h x y (lt_of_le_of_ne (hω0 x) (Ne.symm hx)) (lt_of_le_of_ne (hω0 y) (Ne.symm hy))]
  · -- The least success probability among the problems of positive weight.
    have hne : (univ.filter fun x ↦ 0 < ω x).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
      have : ∑ x, ω x = 0 := sum_eq_zero fun x _ ↦ le_antisymm (not_lt.1 (h (mem_univ x)))
        (hω0 x)
      linarith
    obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image _ p hne
    have hx₀' : 0 < ω x₀ := (mem_filter.1 hx₀).2
    exact ⟨p x₀, hpos x₀ hx₀', hup (p x₀) fun x hx ↦ hmin x (mem_filter.2 ⟨mem_univ x, hx⟩)⟩

/-- **For weights $\omega \ge 0$ and numbers $p(x) \le 1$, the sum
$f(k) = \sum_x \omega(x) (1 - p(x))^k$ satisfies $f(k + 1)^2 \le f(k) f(k + 2)$; so
$1 - f(k + 1)/f(k)$, for success probabilities the probability that the next attempt solves a
problem still unsolved, does not increase as long as $f(k + 1) > 0$, and it tends to $p(x_0)$ for a
problem $x_0$ of positive weight with $p(x_0) < 1$ and the smallest $p$ among the problems of
positive weight.** Let $X$ be a finite set of problems, $\omega(x) \ge 0$ weights, $p(x) \le 1$
real numbers, and $f(k) = \sum_x \omega(x) (1 - p(x))^k$. When the $p(x)$ are success probabilities
in $[0, 1]$ and $\omega$ has total $1$, $f(k)$ is the mean share of problems, weighted by $\omega$,
that are unsolved after $k$ independent attempts on every problem. Then, if $f(k) > 0$, the ratio
$1 - f(k + 1)/f(k)$ is the probability that the next attempt solves a problem drawn with the
weights $\omega$ and unsolved after $k$ attempts. In general:

1. $f(k + 1)^2 \le f(k) f(k + 2)$ for every $k$;
2. if $f(k + 1) > 0$, then $1 - f(k + 2)/f(k + 1) \le 1 - f(k + 1)/f(k)$;
3. if $\omega(x_0) > 0$, $p(x_0) < 1$ and $p(x_0) \le p(x)$ whenever $\omega(x) > 0$, then
   $1 - f(k + 1)/f(k)$ tends to $p(x_0)$ as $k$ tends to infinity.

Source: derived here. -/
theorem unsolvedShare_sq_le_mul {ω p : X → ℝ} (hω0 : ∀ x, 0 ≤ ω x) (hp1 : ∀ x, p x ≤ 1) :
    (∀ k, unsolvedShare ω p (k + 1) ^ 2 ≤ unsolvedShare ω p k * unsolvedShare ω p (k + 2)) ∧
    (∀ k, 0 < unsolvedShare ω p (k + 1) →
      1 - unsolvedShare ω p (k + 2) / unsolvedShare ω p (k + 1) ≤
        1 - unsolvedShare ω p (k + 1) / unsolvedShare ω p k) ∧
    ∀ x₀, 0 < ω x₀ → p x₀ < 1 → (∀ x, 0 < ω x → p x₀ ≤ p x) →
      Tendsto (fun k ↦ 1 - unsolvedShare ω p (k + 1) / unsolvedShare ω p k) atTop
        (𝓝 (p x₀)) := by
  have hq0 : ∀ x, 0 ≤ 1 - p x := fun x ↦ sub_nonneg.2 (hp1 x)
  have hnn : ∀ k, 0 ≤ unsolvedShare ω p k := fun k ↦
    sum_nonneg fun x _ ↦ mul_nonneg (hω0 x) (pow_nonneg (hq0 x) k)
  -- Log-convexity: the Cauchy–Schwarz inequality for the weights `ω (1 - p) ^ k`.
  have hlc : ∀ k, unsolvedShare ω p (k + 1) ^ 2 ≤
      unsolvedShare ω p k * unsolvedShare ω p (k + 2) := fun k ↦
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ ↦ mul_nonneg (hω0 x) (pow_nonneg (hq0 x) k))
      (fun x _ ↦ mul_nonneg (hω0 x) (pow_nonneg (hq0 x) (k + 2))) fun x _ ↦ le_of_eq (by ring)
  refine ⟨hlc, fun k hk ↦ ?_, fun x₀ hx₀ hpx₀ hmin ↦ ?_⟩
  · have h0 : 0 < unsolvedShare ω p k := by
      rcases (hnn k).eq_or_lt with h | h
      · have := hlc k
        rw [← h, zero_mul] at this
        nlinarith
      · exact h
    have := hlc k
    rw [sub_le_sub_iff_left, div_le_div_iff₀ h0 hk]
    nlinarith
  · -- Divide by the power of the largest failure probability `q`.
    set q := 1 - p x₀ with hq
    have hqpos : 0 < q := by rw [hq]; linarith
    have hq1 : (1 - p x₀) / q = 1 := div_self hqpos.ne'
    set L : X → ℝ := fun x ↦ if p x = p x₀ then ω x else 0 with hL
    set g : ℕ → ℝ := fun k ↦ unsolvedShare ω p k / q ^ k with hg
    have hterm : ∀ x, Tendsto (fun k : ℕ ↦ ω x * ((1 - p x) / q) ^ k) atTop (𝓝 (L x)) := by
      intro x
      rcases (hω0 x).eq_or_lt with h | h
      · simp only [hL, ← h, zero_mul, ite_self]
        exact tendsto_const_nhds
      · by_cases he : p x = p x₀
        · have hc : ∀ k : ℕ, ω x * ((1 - p x) / q) ^ k = ω x := fun k ↦ by
            rw [he, hq1, one_pow, mul_one]
          have hLx : L x = ω x := by simp [hL, he]
          rw [hLx]
          exact tendsto_const_nhds.congr fun k ↦ (hc k).symm
        · have hlt : p x₀ < p x := lt_of_le_of_ne (hmin x h) (Ne.symm he)
          have hr0 : 0 ≤ (1 - p x) / q := div_nonneg (hq0 x) hqpos.le
          have hr1 : (1 - p x) / q < 1 := by rw [div_lt_one hqpos]; linarith
          simp only [hL, he, ↓reduceIte]
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (ω x)
    have hgeq : ∀ k, g k = ∑ x, ω x * ((1 - p x) / q) ^ k := fun k ↦ by
      simp only [hg, unsolvedShare, sum_div, div_pow, mul_div_assoc]
    have hglim : Tendsto g atTop (𝓝 (∑ x, L x)) := by
      simp only [funext hgeq]
      exact tendsto_finsetSum _ fun x _ ↦ hterm x
    have hc : 0 < ∑ x, L x := by
      have hL0 : ∀ x, 0 ≤ L x := fun x ↦ by simp only [hL]; split_ifs <;> simp [hω0 x]
      refine lt_of_lt_of_le ?_ (single_le_sum (fun x _ ↦ hL0 x) (mem_univ x₀))
      simp [hL, hx₀]
    have hgpos : ∀ k, 0 < g k := by
      intro k
      rw [hgeq]
      refine lt_of_lt_of_le ?_ (single_le_sum (fun x _ ↦ mul_nonneg (hω0 x)
        (pow_nonneg (div_nonneg (hq0 x) hqpos.le) k)) (mem_univ x₀))
      rw [hq1, one_pow, mul_one]
      exact hx₀
    have hratio : ∀ k, 1 - unsolvedShare ω p (k + 1) / unsolvedShare ω p k =
        1 - q * (g (k + 1) / g k) := by
      intro k
      have hqk : q ^ k ≠ 0 := pow_ne_zero _ hqpos.ne'
      have h0 : unsolvedShare ω p k ≠ 0 := by
        have he : unsolvedShare ω p k = g k * q ^ k := by
          simp only [hg]
          field_simp
        rw [he]
        exact (mul_pos (hgpos k) (pow_pos hqpos k)).ne'
      simp only [hg, pow_succ]
      field_simp
    simp only [hratio]
    have hlim := ((tendsto_add_atTop_iff_nat 1).2 hglim).div hglim hc.ne'
    rw [div_self hc.ne'] at hlim
    have := (hlim.const_mul q).const_sub 1
    rw [mul_one, hq, sub_sub_cancel] at this
    exact this

/-! ### The law with density `b θ ^ (b - 1)` -/

-- The density of a beta law integrates to one over the open unit interval.
private theorem integral_Ioo_betaPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ θ in Set.Ioo (0 : ℝ) 1, betaPDFReal α β θ = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ ?_]
  · rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun θ ↦ Cslib.MachineLearning.Bayesian.betaPDFReal_nonneg hα hβ θ)
      (measurable_betaPDFReal α β).aestronglyMeasurable]
    have : ∫⁻ θ, ENNReal.ofReal (betaPDFReal α β θ) = 1 := lintegral_betaPDF_eq_one hα hβ
    rw [this, ENNReal.toReal_one]
  · simp only [betaPDFReal, ite_eq_right_iff]
    exact fun h ↦ absurd h hθ

-- The normalizer of the law with density `b θ ^ (b - 1)`.
private theorem beta_one {b : ℝ} (hb : 0 < b) : beta b 1 = 1 / b := by
  rw [beta, Real.Gamma_one, mul_one, Real.Gamma_add_one hb.ne']
  field_simp [(Real.Gamma_pos_of_pos hb).ne']

-- The product, through the Gamma function.
private theorem prod_eq_Gamma {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∏ j ∈ range k, ((j : ℝ) + 1) / (b + j + 1) =
      Real.Gamma (b + 1) * Real.Gamma (k + 1) / Real.Gamma (k + 1 + b) := by
  induction k with
  | zero =>
    simp only [range_zero, prod_empty, Nat.cast_zero, zero_add, Real.Gamma_one, mul_one,
      add_comm 1 b]
    exact (div_self (Real.Gamma_pos_of_pos (by linarith)).ne').symm
  | succ n ih =>
    rw [prod_range_succ, ih]
    have h1 : (0 : ℝ) < n + 1 + b := by positivity
    push_cast
    rw [show (n : ℝ) + 1 + 1 + b = (n + 1 + b) + 1 by ring, Real.Gamma_add_one h1.ne',
      Real.Gamma_add_one (by positivity : ((n : ℝ) + 1) ≠ 0)]
    have h2 := Real.Gamma_pos_of_pos h1
    field_simp
    ring

/-- **If the success probability has the density $b\, \theta^{b - 1}$ on $[0, 1]$, with $b > 0$,
the probability that $k$ independent attempts on a problem all fail is
$F(k) = \prod_{j=1}^{k} j/(b + j) = \Gamma(b + 1) \Gamma(k + 1)/\Gamma(k + 1 + b)$; $F(k) k^b$
tends to $\Gamma(b + 1)$, $F(c k)/F(k)$ tends to $c^{-b}$ for every integer $c \ge 1$,
$F(k) \ge k^{-b}/(1 + b)$ for $k \ge 1$, and $F(k) \le (k + 1)^{-b}$ when $b \le 1$.** Let $b > 0$
and $F(k) = \prod_{j=1}^{k} j/(b + j)$. Then:

1. $\int_0^1 (1 - \theta)^k\, b\, \theta^{b - 1}\, d\theta = F(k)$ for every $k \ge 0$;
2. $F(k) = \Gamma(b + 1) \Gamma(k + 1)/\Gamma(k + 1 + b)$;
3. $F(k)\, k^b$ tends to $\Gamma(b + 1)$ as $k$ tends to infinity;
4. for every integer $c \ge 1$, $F(c k)/F(k)$ tends to $c^{-b}$;
5. $k^{-b}/(1 + b) \le F(k)$ for every $k \ge 1$;
6. if $b \le 1$, then $F(k) \le (k + 1)^{-b}$ for every $k \ge 0$.

The density $b\, \theta^{b - 1}$ is that of the beta law with parameters $b$ and $1$.

Source: derived here, except that the value of the integral, in the form of items 1 and 2, is the
probability of no success among $k$ trials in the beta-binomial model: K. P. Murphy, *Probabilistic
Machine Learning: An Introduction*, MIT Press, 2022, Chapter 4 (the beta-binomial model) (not read;
unverified), and C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §2.1.1
(not read; unverified). -/
theorem integral_one_sub_pow_beta {b : ℝ} (hb : 0 < b) :
    let F : ℕ → ℝ := fun k ↦ ∏ j ∈ range k, ((j : ℝ) + 1) / (b + j + 1)
    (∀ k : ℕ, ∫ θ in (0 : ℝ)..1, (1 - θ) ^ k * (b * θ ^ (b - 1)) = F k) ∧
    (∀ k : ℕ, F k = Real.Gamma (b + 1) * Real.Gamma (k + 1) / Real.Gamma (k + 1 + b)) ∧
    Tendsto (fun k : ℕ ↦ F k * (k : ℝ) ^ b) atTop (𝓝 (Real.Gamma (b + 1))) ∧
    (∀ c : ℕ, 0 < c → Tendsto (fun k ↦ F (c * k) / F k) atTop (𝓝 ((c : ℝ) ^ (-b)))) ∧
    (∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ (-b) / (1 + b) ≤ F k) ∧
    (b ≤ 1 → ∀ k : ℕ, F k ≤ ((k : ℝ) + 1) ^ (-b)) := by
  intro F
  have hF : ∀ k, F k = Real.Gamma (b + 1) * Real.Gamma (k + 1) / Real.Gamma (k + 1 + b) :=
    prod_eq_Gamma hb
  have hFpos : ∀ k, 0 < F k := fun k ↦ prod_pos fun j _ ↦ by positivity
  have hFsucc : ∀ k, F (k + 1) = F k * (((k : ℝ) + 1) / (b + k + 1)) := fun k ↦
    prod_range_succ _ k
  -- The integral.
  have hint : ∀ k : ℕ, ∫ θ in (0 : ℝ)..1, (1 - θ) ^ k * (b * θ ^ (b - 1)) = F k := by
    intro k
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hcongr : Set.EqOn (fun θ : ℝ ↦ (1 - θ) ^ k * (b * θ ^ (b - 1)))
        (fun θ ↦ beta b (1 + k) / beta b 1 * betaPDFReal b (1 + k) θ) (Set.Ioo 0 1) := by
      intro θ hθ
      have h := Cslib.MachineLearning.Bayesian.betaPDFReal_mul_pow hb one_pos 0 k θ
      simp only [Nat.cast_zero, add_zero, pow_zero, one_mul] at h
      change (1 - θ) ^ k * (b * θ ^ (b - 1)) = beta b (1 + k) / beta b 1 * betaPDFReal b (1 + k) θ
      rw [← h]
      simp only [betaPDFReal, hθ.1, hθ.2, and_self, ↓reduceIte, beta_one hb, sub_self,
        Real.rpow_zero, mul_one, one_div_one_div]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      integral_Ioo_betaPDFReal hb (by positivity), mul_one, hF, beta, beta, Real.Gamma_one,
      Real.Gamma_add_one hb.ne']
    have h1 := Real.Gamma_pos_of_pos hb
    have h2 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < b + (1 + k))
    rw [show (1 : ℝ) + k = k + 1 by ring, show b + (k + 1) = k + 1 + b by ring]
    field_simp
  -- The product times `k ^ b` is `b` times Euler's sequence for the Gamma function.
  have hseq : ∀ k : ℕ, F k * (k : ℝ) ^ b = b * Real.GammaSeq b k := by
    intro k
    simp only [F, Real.GammaSeq, prod_range_succ', prod_div_distrib]
    have hfac : ∏ j ∈ range k, ((j : ℝ) + 1) = (k.factorial : ℝ) := by
      rw [← Finset.prod_range_add_one_eq_factorial]
      push_cast
      rfl
    rw [hfac]
    have hprod : ∏ j ∈ range k, (b + ((j + 1 : ℕ) : ℝ)) = ∏ j ∈ range k, (b + j + 1) :=
      prod_congr rfl fun j _ ↦ by push_cast; ring
    rw [hprod, Nat.cast_zero, add_zero]
    have hp : 0 < ∏ j ∈ range k, (b + j + 1) := prod_pos fun j _ ↦ by positivity
    field_simp
  have hlim : Tendsto (fun k : ℕ ↦ F k * (k : ℝ) ^ b) atTop (𝓝 (Real.Gamma (b + 1))) := by
    simp only [hseq]
    rw [Real.Gamma_add_one hb.ne']
    exact (Real.GammaSeq_tendsto_Gamma b).const_mul b
  have hG : 0 < Real.Gamma (b + 1) := Real.Gamma_pos_of_pos (by positivity)
  refine ⟨hint, hF, hlim, fun c hc ↦ ?_, fun k hk ↦ ?_, fun hb1 k ↦ ?_⟩
  · -- The ratio, through the limit of the product times `k ^ b`.
    have hck : Tendsto (fun k : ℕ ↦ c * k) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k hc) tendsto_id
    have h2 := ((hlim.comp hck).div hlim hG.ne').const_mul ((c : ℝ) ^ (-b))
    rw [div_self hG.ne', mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
    simp only [Pi.div_apply, Function.comp_apply, Nat.cast_mul]
    rw [Real.mul_rpow hc0.le hk0.le, Real.rpow_neg hc0.le]
    have h3 := Real.rpow_pos_of_pos hc0 b
    have h4 := Real.rpow_pos_of_pos hk0 b
    have h5 := hFpos k
    field_simp
  · -- The lower bound, by induction from one attempt.
    have hind : ∀ n : ℕ, 1 ≤ (1 + b) * (F (n + 1) * ((n : ℝ) + 1) ^ b) := by
      intro n
      induction n with
      | zero =>
        have h1 : F (0 + 1) = 1 / (b + 1) := by
          rw [hFsucc 0]
          simp [F]
        rw [h1]
        simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
        rw [add_comm 1 b, mul_one_div, div_self (by positivity)]
      | succ n ih =>
        have hn : (0 : ℝ) < n + 1 := by positivity
        -- One more attempt multiplies the product times the power by at least one.
        have hstep : 1 ≤ ((n : ℝ) + 1 + 1) / (b + (n + 1) + 1) *
            (((n : ℝ) + 1 + 1) / (n + 1)) ^ b := by
          have hr : 0 < ((n : ℝ) + 1 + 1) / (n + 1) := by positivity
          have he : 1 + b * Real.log (((n : ℝ) + 1 + 1) / (n + 1)) ≤
              (((n : ℝ) + 1 + 1) / (n + 1)) ^ b := by
            rw [Real.rpow_def_of_pos hr]
            linarith [Real.add_one_le_exp (Real.log (((n : ℝ) + 1 + 1) / (n + 1)) * b)]
          have hl := Real.one_sub_inv_le_log_of_pos hr
          rw [inv_div] at hl
          have h1 : 1 + b * (1 - (n + 1) / ((n : ℝ) + 1 + 1)) ≤
              (((n : ℝ) + 1 + 1) / (n + 1)) ^ b :=
            le_trans (by nlinarith [mul_le_mul_of_nonneg_left hl hb.le]) he
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
          calc b + (n + 1) + 1 = ((n : ℝ) + 1 + 1) * (1 + b * (1 - (n + 1) / (n + 1 + 1))) := by
                field_simp; ring
            _ ≤ ((n : ℝ) + 1 + 1) * (((n : ℝ) + 1 + 1) / (n + 1)) ^ b :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
        have hpow : (((n + 1 : ℕ) : ℝ) + 1) ^ b = ((n : ℝ) + 1) ^ b *
            (((n : ℝ) + 1 + 1) / (n + 1)) ^ b := by
          rw [Real.div_rpow (by positivity) hn.le]
          push_cast
          field_simp [(Real.rpow_pos_of_pos hn b).ne']
        rw [hFsucc (n + 1), hpow]
        push_cast
        have hA := hFpos (n + 1)
        have hB := Real.rpow_pos_of_pos hn b
        calc (1 : ℝ) ≤ (1 + b) * (F (n + 1) * ((n : ℝ) + 1) ^ b) * 1 := by rw [mul_one]; exact ih
          _ ≤ (1 + b) * (F (n + 1) * ((n : ℝ) + 1) ^ b) * (((n : ℝ) + 1 + 1) /
              (b + (n + 1) + 1) * (((n : ℝ) + 1 + 1) / (n + 1)) ^ b) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = _ := by ring
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have h := hind n
    push_cast
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [Real.rpow_neg hn.le, div_le_iff₀ (by positivity)]
    have hB := Real.rpow_pos_of_pos hn b
    rw [inv_eq_one_div, div_le_iff₀ hB]
    have e : F (n + 1) * (1 + b) * ((n : ℝ) + 1) ^ b = (1 + b) * (F (n + 1) * ((n : ℝ) + 1) ^ b) :=
      by ring
    linarith
  · -- The upper bound, by induction.
    have hind : ∀ n : ℕ, F n * ((n : ℝ) + 1) ^ b ≤ 1 := by
      intro n
      induction n with
      | zero => simp [F]
      | succ n ih =>
        have hn : (0 : ℝ) < n + 1 := by positivity
        have hstep : ((n : ℝ) + 1) / (b + n + 1) * (((n : ℝ) + 1 + 1) / (n + 1)) ^ b ≤ 1 := by
          have hB := rpow_one_add_le_one_add_mul_self
            (by have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
                linarith : (-1 : ℝ) ≤ 1 / ((n : ℝ) + 1)) hb.le hb1
          have e : 1 + 1 / ((n : ℝ) + 1) = ((n : ℝ) + 1 + 1) / (n + 1) := by field_simp
          rw [e] at hB
          rw [div_mul_eq_mul_div, div_le_one (by positivity)]
          calc ((n : ℝ) + 1) * (((n : ℝ) + 1 + 1) / (n + 1)) ^ b ≤
              ((n : ℝ) + 1) * (1 + b * (1 / ((n : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left hB hn.le
            _ = b + n + 1 := by field_simp; ring
        have hpow : (((n + 1 : ℕ) : ℝ) + 1) ^ b = ((n : ℝ) + 1) ^ b *
            (((n : ℝ) + 1 + 1) / (n + 1)) ^ b := by
          rw [Real.div_rpow (by positivity) hn.le]
          push_cast
          field_simp [(Real.rpow_pos_of_pos hn b).ne']
        rw [hFsucc, hpow]
        have hA := hFpos n
        have hB := Real.rpow_pos_of_pos hn b
        calc F n * (((n : ℝ) + 1) / (b + n + 1)) * (((n : ℝ) + 1) ^ b *
              (((n : ℝ) + 1 + 1) / (n + 1)) ^ b) =
            F n * ((n : ℝ) + 1) ^ b * (((n : ℝ) + 1) / (b + n + 1) *
              (((n : ℝ) + 1 + 1) / (n + 1)) ^ b) := by ring
          _ ≤ 1 * 1 := mul_le_mul ih hstep (by positivity) zero_le_one
          _ = 1 := one_mul 1
    have hn : (0 : ℝ) < k + 1 := by positivity
    rw [Real.rpow_neg hn.le, inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos hn b)]
    exact hind k

end Cslib.MachineLearning.VerifiableRewards.AttemptsOnMixedProblems
