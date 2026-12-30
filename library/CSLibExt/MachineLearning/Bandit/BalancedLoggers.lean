/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CorrelatedEquilibrium
public import MathlibExt.Probability.FiniteProbability

/-!
# Several logging policies: the balance heuristic

Data for evaluating a target policy often come from several logging policies, with $n_i$ draws from
the law $q_i$ of logger $i$ and $N = \sum_i n_i$ draws in all. The value $\mu = \sum_y \pi(y) f(y)$
of a target law $\pi$ can be estimated by weighting each draw by its own logger, $\pi / q_i$, or by
the mixture $\bar q = \sum_i (n_i / N) q_i$ of the loggers (the balance heuristic). Which estimate
has the smaller variance, and is the mixture the best way to combine the data? Here each draw $d$
has its own law $q_d$ (draws from the same logger share it), the draws are independent, and $f$ is a
real function, of any sign, on a finite set $Y$ of outcomes.

* `mixture`, `naiveEstimate`, `balancedEstimate`, `weightedEstimate`: for draws of law
  $\prod_d q_d(\omega_d)$, the mixture $\bar q = \frac{1}{N} \sum_d q_d$ and the estimates
  $\frac{1}{N} \sum_d \pi f / q_d$, $\frac{1}{N} \sum_d \pi f / \bar q$ and
  $\sum_d c_d \, \pi f / q_d$ at the draws.
* `balancedEstimate_mean_variance`: when $\bar q$ charges every point where $\pi f \ne 0$, the
  balanced estimate has mean $\mu$ and variance
  $\frac{1}{N} \sum_y \pi^2 f^2 / \bar q - \frac{1}{N^2} \sum_d m_d^2$, where
  $m_d = \sum_y q_d \, \pi f / \bar q$.
* `variance_balanced_le_mixture_le_naive`: when every $q_d$ charges every point where $\pi f \ne 0$,
  the variance of the balanced estimate is at most
  $\frac{1}{N} (\sum_y \pi^2 f^2 / \bar q - \mu^2)$, the variance of the same estimate from $N$
  independent draws of the mixture, which is at most
  $\frac{1}{N^2} \sum_d (\sum_y \pi^2 f^2 / q_d - \mu^2)$, the variance of the estimate that weights
  each draw by its own law.
* `balanced_and_weighted_examples`: with two draws on two outcomes, $\pi$ uniform and $f = 1$, the
  balanced estimate can have variance $34/441$ while the first draw alone has variance $0$, and
  variance $0$ while every combination of the two draws with weights of sum $1$ has variance at
  least $8/9$.

**Reading.** When every logger charges every point where $\pi f \ne 0$, the first step of the chain
is what drawing each logger's count exactly, stratifying over the loggers, saves against drawing
from the mixture: the spread of the means $m_d$ of the draws. The second step is the
harmonic–arithmetic mean inequality $\frac{1}{N} \sum_d 1 / q_d(y) \ge 1 / \bar q(y)$. Neither the
balance heuristic nor the best combination of the per-logger estimates has the smaller variance for
every family of loggers. Nothing is stated about loggers that are estimated from the data.

## References

* E. Veach and L. J. Guibas, *Optimally combining sampling techniques for Monte Carlo rendering*,
  Proceedings of SIGGRAPH 95 (1995).
* A. Agarwal, S. Basu, T. Schnabel and T. Joachims, *Effective evaluation using logged bandit
  feedback from multiple loggers*, Proceedings of the 23rd ACM SIGKDD International Conference on
  Knowledge Discovery and Data Mining (2017).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.BalancedLoggers

open Finset MathlibExt.Probability.FiniteProbability
open MathlibExt.GameTheory.CorrelatedEquilibrium (productDist)

variable {Y D : Type*} [Fintype Y] [Fintype D] [DecidableEq D]

/-- **Mixture of the laws of the draws.** For a finite set $D$ of $N$ draws and weights
$q_d : Y \to \mathbb{R}$ for each draw $d$, the mixture is $\bar q(y) = \frac{1}{N} \sum_d q_d(y)$.
With $n_i$ draws from the law $q_i$ of logger $i$, it is $\sum_i (n_i / N) q_i$.

Source: the mixture of the balance heuristic of E. Veach and L. J. Guibas, *Optimally combining
sampling techniques for Monte Carlo rendering*, Proceedings of SIGGRAPH 95 (1995), in substance. -/
noncomputable def mixture (q : D → Y → ℝ) (y : Y) : ℝ := (∑ d, q d y) / Fintype.card D

/-- **Weighted combination of the per-draw estimates.** For a finite set $D$ of draws, weights
$q_d : Y \to \mathbb{R}$ for each draw $d$, real functions $\pi$ (the target) and $f$ on $Y$ and
real coefficients $c_d$, the estimate at an assignment $\omega : D \to Y$ is
$\sum_d c_d \, \pi(\omega_d) f(\omega_d) / q_d(\omega_d)$, with $x / 0 = 0$. With
$c_d = \lambda_i / n_i$ for the $n_i$ draws of logger $i$, it combines the estimates of the loggers
with weights $\lambda_i$.

Source: introduced here as notation. -/
noncomputable def weightedEstimate (q : D → Y → ℝ) (π f : Y → ℝ) (c : D → ℝ) (ω : D → Y) : ℝ :=
  ∑ d, c d * (π (ω d) * f (ω d) / q d (ω d))

/-- **Estimate that weights each draw by its own law.** For a finite set $D$ of $N$ draws, weights
$q_d : Y \to \mathbb{R}$ for each draw $d$ and real functions $\pi$ (the target) and $f$ on $Y$, the
estimate at an assignment $\omega : D \to Y$ is
$\frac{1}{N} \sum_d \pi(\omega_d) f(\omega_d) / q_d(\omega_d)$, with $x / 0 = 0$. With a single
logger it is the importance-sampling estimate.

Source: the naive estimate of A. Agarwal, S. Basu, T. Schnabel and T. Joachims, *Effective
evaluation using logged bandit feedback from multiple loggers*, Proceedings of the 23rd ACM SIGKDD
International Conference on Knowledge Discovery and Data Mining (2017), in substance. -/
noncomputable def naiveEstimate (q : D → Y → ℝ) (π f : Y → ℝ) (ω : D → Y) : ℝ :=
  (∑ d, π (ω d) * f (ω d) / q d (ω d)) / Fintype.card D

/-- **Balanced estimate.** For a finite set $D$ of $N$ draws, weights $q_d : Y \to \mathbb{R}$ for
each draw $d$ with mixture $\bar q$ and real functions $\pi$ (the target) and $f$ on $Y$, the
estimate at an assignment $\omega : D \to Y$ is
$\frac{1}{N} \sum_d \pi(\omega_d) f(\omega_d) / \bar q(\omega_d)$, with $x / 0 = 0$.

Source: the balance heuristic of E. Veach and L. J. Guibas, *Optimally combining sampling techniques
for Monte Carlo rendering*, Proceedings of SIGGRAPH 95 (1995), and the balanced estimate of A.
Agarwal, S. Basu, T. Schnabel and T. Joachims, *Effective evaluation using logged bandit feedback
from multiple loggers*, Proceedings of the 23rd ACM SIGKDD International Conference on Knowledge
Discovery and Data Mining (2017), in substance. -/
noncomputable def balancedEstimate (q : D → Y → ℝ) (π f : Y → ℝ) (ω : D → Y) : ℝ :=
  (∑ d, π (ω d) * f (ω d) / mixture q (ω d)) / Fintype.card D

section Proofs

variable (q : D → Y → ℝ)

-- the mean of a product of functions of distinct draws
private lemma expectation_prod (F : D → Y → ℝ) :
    expectation (productDist q) (fun ω => ∏ d, F d (ω d)) = ∏ d, ∑ y, q d y * F d y := by
  unfold expectation productDist
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun ω _ => ?_
  rw [prod_mul_distrib]

private lemma sum_weights (hq1 : ∀ d, ∑ y, q d y = 1) : ∑ ω, productDist q ω = 1 := by
  have h := expectation_prod q (fun _ _ => 1)
  simp only [prod_const_one, mul_one, hq1, expectation] at h
  simpa using h

-- the mean of a function of one draw
private lemma expectation_coord (hq1 : ∀ d, ∑ y, q d y = 1) (k : D) (g : Y → ℝ) :
    expectation (productDist q) (fun ω => g (ω k)) = ∑ y, q k y * g y := by
  have e : (fun ω : D → Y => g (ω k)) =
      fun ω => ∏ d, (fun d y => if d = k then g y else 1) d (ω d) := by
    funext ω
    rw [prod_ite_eq']
    simp
  rw [e]
  refine (expectation_prod q (fun d y => if d = k then g y else 1)).trans ?_
  rw [prod_eq_single k (fun d _ hd => by simp [hd, hq1]) (fun h => absurd (mem_univ k) h)]
  simp

-- the mean of a product of functions of two distinct draws
private lemma expectation_coord_mul (hq1 : ∀ d, ∑ y, q d y = 1) {k l : D} (hkl : k ≠ l)
    (g h : Y → ℝ) : expectation (productDist q) (fun ω => g (ω k) * h (ω l)) =
      (∑ y, q k y * g y) * ∑ y, q l y * h y := by
  have e : (fun ω : D → Y => g (ω k) * h (ω l)) = fun ω => ∏ d,
      (fun d y => (if d = k then g y else 1) * (if d = l then h y else 1)) d (ω d) := by
    funext ω
    rw [prod_mul_distrib, prod_ite_eq', prod_ite_eq']
    simp
  rw [e]
  refine (expectation_prod q
    (fun d y => (if d = k then g y else 1) * (if d = l then h y else 1))).trans ?_
  have hc : ∀ d, ∑ y, q d y * ((if d = k then g y else 1) * (if d = l then h y else 1)) =
      (if d = k then ∑ y, q k y * g y else 1) * (if d = l then ∑ y, q l y * h y else 1) := by
    intro d
    by_cases hk : d = k
    · subst hk
      simp [hkl]
    · by_cases hl : d = l
      · subst hl
        simp [hk]
      · simp [hk, hl, hq1]
  simp only [hc, prod_mul_distrib, prod_ite_eq', mem_univ, ↓reduceIte]

-- mean and variance of a sum of functions of the draws, one function per draw
private lemma mean_variance_sum (hq1 : ∀ d, ∑ y, q d y = 1) (g : D → Y → ℝ) :
    expectation (productDist q) (fun ω => ∑ d, g d (ω d)) = ∑ d, ∑ y, q d y * g d y ∧
    variance (productDist q) (fun ω => ∑ d, g d (ω d)) =
      ∑ d, (∑ y, q d y * g d y ^ 2 - (∑ y, q d y * g d y) ^ 2) := by
  have hE : expectation (productDist q) (fun ω => ∑ d, g d (ω d)) = ∑ d, ∑ y, q d y * g d y := by
    rw [expectation_sum]
    exact sum_congr rfl fun d _ => expectation_coord q hq1 d (g d)
  refine ⟨hE, ?_⟩
  rw [variance_eq_sub (sum_weights q hq1), hE]
  have h2 : expectation (productDist q) (fun ω => (∑ d, g d (ω d)) ^ 2) =
      ∑ k, ∑ l, (if k = l then ∑ y, q k y * g k y ^ 2
        else (∑ y, q k y * g k y) * ∑ y, q l y * g l y) := by
    have e : (fun ω : D → Y => (∑ d, g d (ω d)) ^ 2) =
        fun ω => ∑ k, ∑ l, g k (ω k) * g l (ω l) := by
      funext ω
      rw [sq, sum_mul_sum]
    rw [e, expectation_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [expectation_sum]
    refine sum_congr rfl fun l _ => ?_
    split_ifs with hkl
    · subst hkl
      refine (expectation_coord q hq1 k (fun y => g k y * g k y)).trans ?_
      exact sum_congr rfl fun y _ => by ring
    · exact expectation_coord_mul q hq1 hkl (g k) (g l)
  rw [h2]
  have hs : ∀ k, ∑ l, (if k = l then ∑ y, q k y * g k y ^ 2
      else (∑ y, q k y * g k y) * ∑ y, q l y * g l y) =
      (∑ y, q k y * g k y ^ 2 - (∑ y, q k y * g k y) ^ 2) +
        ∑ l, (∑ y, q k y * g k y) * ∑ y, q l y * g l y := by
    intro k
    rw [← sum_erase_add _ _ (mem_univ k), ← sum_erase_add _ _ (mem_univ k)]
    rw [sum_congr rfl fun l hl => ite_eq_right (Ne.symm (ne_of_mem_erase hl))]
    simp only [↓reduceIte]
    ring
  rw [sum_congr rfl fun k _ => hs k, sum_add_distrib, sq (∑ d, _), sum_mul_sum]
  ring

omit [Fintype Y] [DecidableEq D] in
private lemma sum_eq_card_mul_mixture [Nonempty D] (y : Y) :
    ∑ d, q d y = Fintype.card D * mixture q y := by
  have hN : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [mixture]
  field_simp

-- mean and variance of the estimate that weights each draw by its own law, scaled by `1 / N`
private lemma naive_mean_variance [Nonempty D] (hq1 : ∀ d, ∑ y, q d y = 1) (π f : Y → ℝ)
    (hcov : ∀ d y, π y * f y ≠ 0 → 0 < q d y) :
    expectation (productDist q) (naiveEstimate q π f) = ∑ y, π y * f y ∧
    variance (productDist q) (naiveEstimate q π f) =
      (∑ d, ((∑ y, (π y * f y) ^ 2 / q d y) - (∑ y, π y * f y) ^ 2)) /
        (Fintype.card D : ℝ) ^ 2 := by
  set N : ℝ := (Fintype.card D : ℝ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : naiveEstimate q π f =
      fun ω => ∑ d, (fun d y => π y * f y / q d y / N) d (ω d) := by
    funext ω
    simp only [naiveEstimate, sum_div, N]
  obtain ⟨hE, hV⟩ := mean_variance_sum q hq1 (fun d y => π y * f y / q d y / N)
  have h1 : ∀ d y, q d y * (π y * f y / q d y / N) = π y * f y / N := by
    intro d y
    by_cases h : π y * f y = 0
    · simp [h]
    · have := (hcov d y h).ne'
      field_simp
  have h2 : ∀ d y, q d y * (π y * f y / q d y / N) ^ 2 = (π y * f y) ^ 2 / q d y / N ^ 2 := by
    intro d y
    by_cases h : q d y = 0
    · simp [h]
    · field_simp
  rw [e]
  refine ⟨hE.trans ?_, hV.trans ?_⟩
  · simp only [h1, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    simp only [N, mul_comm]
  · simp only [h1, h2]
    rw [sum_div]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_div, ← sum_div, div_pow]
    ring

-- the variance of a weighted combination of the per-draw estimates
private lemma variance_weightedEstimate (hq1 : ∀ d, ∑ y, q d y = 1) (π f : Y → ℝ) (c : D → ℝ) :
    variance (productDist q) (weightedEstimate q π f c) =
      ∑ d, (∑ y, q d y * (c d * (π y * f y / q d y)) ^ 2 -
        (∑ y, q d y * (c d * (π y * f y / q d y))) ^ 2) :=
  (mean_variance_sum q hq1 (fun d y => c d * (π y * f y / q d y))).2

end Proofs

/-- **When the mixture of the laws charges every point where $\pi f \ne 0$, the balanced estimate
has mean $\mu$ and variance
$\frac{1}{N} \sum_y \pi(y)^2 f(y)^2 / \bar q(y) - \frac{1}{N^2} \sum_d m_d^2$.** Each draw
contributes $\pi f / \bar q$ at an outcome of law $q_d$, and summed over the draws these laws add up
to $N \bar q$, which cancels the denominator in the mean. Let $Y$ be a finite set of outcomes and
$D$ a finite nonempty set of $N$ draws, and for each draw $d$ let $q_d : Y \to \mathbb{R}$ be
weights with $\sum_y q_d(y) = 1$ (a probability law when they are nonnegative). An assignment
$\omega : D \to Y$ of an outcome to each draw has weight $\prod_d q_d(\omega_d)$; means and
variances are taken with these weights, the law of independent draws $\omega_d$ with laws $q_d$. Let
$\bar q = \frac{1}{N} \sum_d q_d$, let $\pi$ and $f$ be real functions on $Y$ and
$\mu = \sum_y \pi(y) f(y)$, and read $x / 0$ as $0$. Assume $\bar q(y) > 0$ whenever
$\pi(y) f(y) \ne 0$. Then:

1. the balanced estimate has mean $\mu$;
2. its variance is $\frac{1}{N} \sum_y \pi(y)^2 f(y)^2 / \bar q(y) - \frac{1}{N^2} \sum_d m_d^2$,
   where $m_d = \sum_y q_d(y) \pi(y) f(y) / \bar q(y)$.

Source: in substance, the mean of the balance heuristic and the form of the variance of such
estimates, a second moment minus the squares of the means of the draws, are in E. Veach and L. J.
Guibas, *Optimally combining sampling techniques for Monte Carlo rendering*, Proceedings of SIGGRAPH
95 (1995). Derived here: this formula for the balance heuristic, and the proof. -/
theorem balancedEstimate_mean_variance [Nonempty D] (q : D → Y → ℝ)
    (hq1 : ∀ d, ∑ y, q d y = 1) (π f : Y → ℝ)
    (hcov : ∀ y, π y * f y ≠ 0 → 0 < mixture q y) :
    expectation (productDist q) (balancedEstimate q π f) = ∑ y, π y * f y ∧
    variance (productDist q) (balancedEstimate q π f) =
      (∑ y, (π y * f y) ^ 2 / mixture q y) / Fintype.card D -
        (∑ d, (∑ y, q d y * (π y * f y) / mixture q y) ^ 2) / (Fintype.card D : ℝ) ^ 2 := by
  set N : ℝ := (Fintype.card D : ℝ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsum : ∀ y, ∑ d, q d y = N * mixture q y := sum_eq_card_mul_mixture q
  have e : balancedEstimate q π f =
      fun ω => ∑ d, (fun d y => π y * f y / mixture q y / N) d (ω d) := by
    funext ω
    simp only [balancedEstimate, sum_div, N]
  obtain ⟨hE, hV⟩ := mean_variance_sum q hq1 (fun d y => π y * f y / mixture q y / N)
  rw [e]
  refine ⟨hE.trans ?_, hV.trans ?_⟩
  · rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, hsum]
    by_cases h : π y * f y = 0
    · simp [h]
    · have := (hcov y h).ne'
      field_simp
  · rw [sum_sub_distrib, sum_comm]
    have h1 : ∀ y, ∑ d, q d y * (π y * f y / mixture q y / N) ^ 2 =
        (π y * f y) ^ 2 / mixture q y / N := by
      intro y
      rw [← sum_mul, hsum]
      by_cases h : mixture q y = 0
      · simp [h]
      · field_simp
    have h2 : ∀ d, (∑ y, q d y * (π y * f y / mixture q y / N)) ^ 2 =
        (∑ y, q d y * (π y * f y) / mixture q y) ^ 2 / N ^ 2 := by
      intro d
      rw [← div_pow, sum_div]
      congr 1
      refine sum_congr rfl fun y _ => ?_
      ring
    simp only [h1, h2, ← sum_div]

/-- **When every law of the draws charges every point where $\pi f \ne 0$, the variance of the
balanced estimate is at most that of the same estimate from $N$ independent draws of the mixture,
which is at most that of the estimate that weights each draw by its own law.** Drawing each count
exactly, stratifying over the loggers, removes the spread of the means $m_d$ of the draws, which
drawing from the mixture keeps; and weighting by the mixture replaces the arithmetic mean
$\frac{1}{N} \sum_d 1 / q_d(y)$ by the smaller $1 / \bar q(y)$, the harmonic–arithmetic mean
inequality. Let $Y$ be a finite set of outcomes and $D$ a finite nonempty set of $N$ draws, and for
each draw $d$ let $q_d : Y \to \mathbb{R}$ be weights with $\sum_y q_d(y) = 1$ (a probability law
when they are nonnegative). An assignment $\omega : D \to Y$ of an outcome to each draw has weight
$\prod_d q_d(\omega_d)$; means and variances are taken with these weights, the law of independent
draws $\omega_d$ with laws $q_d$. Let $\bar q = \frac{1}{N} \sum_d q_d$, let $\pi$ and $f$ be real
functions on $Y$ and $\mu = \sum_y \pi(y) f(y)$, and read $x / 0$ as $0$. Assume $q_d(y) > 0$ for
every draw $d$ whenever $\pi(y) f(y) \ne 0$. Then:

1. the estimate that weights each draw by its own law has mean $\mu$;
2. the variance of the balanced estimate is at most the variance of the same estimate when every
   draw has the law $\bar q$;
3. that variance is $\frac{1}{N} \left(\sum_y \pi(y)^2 f(y)^2 / \bar q(y) - \mu^2\right)$;
4. it is at most the variance of the estimate that weights each draw by its own law;
5. that variance is $\frac{1}{N^2} \sum_d \left(\sum_y \pi(y)^2 f(y)^2 / q_d(y) - \mu^2\right)$.

Source: in substance, that the balanced estimate has variance at most that of the naive one is in A.
Agarwal, S. Basu, T. Schnabel and T. Joachims, *Effective evaluation using logged bandit feedback
from multiple loggers*, Proceedings of the 23rd ACM SIGKDD International Conference on Knowledge
Discovery and Data Mining (2017). Derived here: the chain through the draws of the mixture, values
of both signs, and the proofs. -/
theorem variance_balanced_le_mixture_le_naive [Nonempty D] (q : D → Y → ℝ)
    (hq1 : ∀ d, ∑ y, q d y = 1) (π f : Y → ℝ)
    (hcov : ∀ d y, π y * f y ≠ 0 → 0 < q d y) :
    expectation (productDist q) (naiveEstimate q π f) = ∑ y, π y * f y ∧
    variance (productDist q) (balancedEstimate q π f) ≤
      variance (productDist fun _ : D => mixture q) (naiveEstimate (fun _ : D => mixture q) π f) ∧
    variance (productDist fun _ : D => mixture q) (naiveEstimate (fun _ : D => mixture q) π f) =
      ((∑ y, (π y * f y) ^ 2 / mixture q y) - (∑ y, π y * f y) ^ 2) / Fintype.card D ∧
    variance (productDist fun _ : D => mixture q) (naiveEstimate (fun _ : D => mixture q) π f) ≤
      variance (productDist q) (naiveEstimate q π f) ∧
    variance (productDist q) (naiveEstimate q π f) =
      (∑ d, ((∑ y, (π y * f y) ^ 2 / q d y) - (∑ y, π y * f y) ^ 2)) /
        (Fintype.card D : ℝ) ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card D := Nat.cast_pos.2 Fintype.card_pos
  have hsum : ∀ y, ∑ d, q d y = Fintype.card D * mixture q y := sum_eq_card_mul_mixture q
  -- the mixture is a law that charges every point of nonzero value
  have hm1 : ∀ _ : D, ∑ y, mixture q y = 1 := fun _ => by
    simp only [mixture, ← sum_div]
    rw [sum_comm]
    simp only [hq1, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact div_self hN.ne'
  have hmcov : ∀ y, π y * f y ≠ 0 → 0 < mixture q y := fun y h => by
    have hpos : 0 < ∑ d, q d y := sum_pos (fun d _ => hcov d y h) univ_nonempty
    rw [mixture]
    exact div_pos hpos hN
  obtain ⟨hNE, hNV⟩ := naive_mean_variance q hq1 π f hcov
  obtain ⟨-, hMV⟩ := naive_mean_variance (fun _ : D => mixture q) hm1 π f
    (fun _ y h => hmcov y h)
  have hB := (balancedEstimate_mean_variance q hq1 π f hmcov).2
  have hMV' : variance (productDist fun _ : D => mixture q)
      (naiveEstimate (fun _ : D => mixture q) π f) =
      ((∑ y, (π y * f y) ^ 2 / mixture q y) - (∑ y, π y * f y) ^ 2) / Fintype.card D := by
    rw [hMV, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  refine ⟨hNE, ?_, hMV', ?_, hNV⟩
  · -- drawing each count exactly saves the spread of the means of the draws
    rw [hB, hMV']
    have hM : ∑ d, ∑ y, q d y * (π y * f y) / mixture q y =
        Fintype.card D * ∑ y, π y * f y := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_div, ← sum_mul, hsum]
      by_cases h : π y * f y = 0
      · simp [h]
      · have := (hmcov y h).ne'
        field_simp
    have hcs := sum_mul_sq_le_sq_mul_sq univ
      (fun d => ∑ y, q d y * (π y * f y) / mixture q y) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul, hM] at hcs
    have key : (∑ y, π y * f y) ^ 2 / Fintype.card D ≤
        (∑ d, (∑ y, q d y * (π y * f y) / mixture q y) ^ 2) / (Fintype.card D : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hN (pow_pos hN 2)]
      nlinarith
    rw [sub_div]
    linarith
  · -- the harmonic mean of the laws is at most their arithmetic mean
    rw [hMV', hNV]
    have hpt : ∀ y, (π y * f y) ^ 2 / mixture q y ≤
        (∑ d, (π y * f y) ^ 2 / q d y) / Fintype.card D := by
      intro y
      by_cases h : π y * f y = 0
      · simp [h]
      · have hq : ∀ d, 0 < q d y := fun d => hcov d y h
        have hS : 0 < ∑ d, q d y := sum_pos (fun d _ => hq d) univ_nonempty
        have hcs := sum_mul_sq_le_sq_mul_sq univ (fun d => √(q d y)) (fun d => 1 / √(q d y))
        have e1 : ∀ d, √(q d y) * (1 / √(q d y)) = 1 := fun d => by
          have := Real.sqrt_pos.2 (hq d)
          field_simp
        have e2 : ∀ d, √(q d y) ^ 2 = q d y := fun d => Real.sq_sqrt (hq d).le
        have e3 : ∀ d, (1 / √(q d y)) ^ 2 = 1 / q d y := fun d => by rw [div_pow, e2, one_pow]
        simp only [e1, e2, e3, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
        have e4 : ∑ d, (π y * f y) ^ 2 / q d y = (π y * f y) ^ 2 * ∑ d, 1 / q d y := by
          rw [mul_sum]
          exact sum_congr rfl fun d _ => by ring
        rw [mixture, e4, div_div_eq_mul_div, div_le_div_iff₀ hS hN]
        have hh := sq_nonneg (π y * f y)
        nlinarith
    have hsumpt := sum_le_sum fun y (_ : y ∈ univ) => hpt y
    rw [← sum_div, sum_comm] at hsumpt
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, div_le_div_iff₀ hN (pow_pos hN 2)]
    rw [le_div_iff₀ hN] at hsumpt
    nlinarith

/-- **With two draws on two outcomes, $\pi$ uniform and $f = 1$: for the laws $(1/2, 1/2)$ and
$(9/10, 1/10)$ the balanced estimate has variance $34/441$ and the first draw alone variance $0$;
for the laws $(9/10, 1/10)$ and $(1/10, 9/10)$ the balanced estimate has variance $0$ and every
combination of the two draws with weights of sum $1$ has variance at least $8/9$, attained.** When
the law of one draw is the target and $f$ is constant, that draw alone is exact while the mixture is
not the target; when the mixture is the target, the balanced estimate is exact while each draw alone
is far from the target. Let $Y = \{0, 1\}$, two draws, $\pi = (1/2, 1/2)$ and $f = 1$, with the
means and variances of the law of independent draws. Then:

1. for the laws $q_0 = (1/2, 1/2)$ and $q_1 = (9/10, 1/10)$, the balanced estimate has variance
   $34/441$;
2. for the same laws, the estimate $\pi(\omega_0) f(\omega_0) / q_0(\omega_0)$ of the first draw
   alone has variance $0$;
3. for the laws $q_0 = (9/10, 1/10)$ and $q_1 = (1/10, 9/10)$, the balanced estimate has variance
   $0$;
4. for the same laws, the least variance of
   $\sum_d c_d \, \pi(\omega_d) f(\omega_d) / q_d(\omega_d)$ over $c_0 + c_1 = 1$ is $8/9$, attained
   at $c = (1/2, 1/2)$.

Source: derived here. -/
theorem balanced_and_weighted_examples :
    let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let f : Fin 2 → ℝ := fun _ => 1
    let q₁ : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1 / 2], ![9 / 10, 1 / 10]]
    let q₂ : Fin 2 → Fin 2 → ℝ := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    variance (productDist q₁) (balancedEstimate q₁ π f) = 34 / 441 ∧
    variance (productDist q₁) (weightedEstimate q₁ π f ![1, 0]) = 0 ∧
    variance (productDist q₂) (balancedEstimate q₂ π f) = 0 ∧
    IsLeast {v | ∃ c : Fin 2 → ℝ, c 0 + c 1 = 1 ∧
      v = variance (productDist q₂) (weightedEstimate q₂ π f c)} (8 / 9) := by
  intro π f q₁ q₂
  have h₁ : ∀ d, ∑ y, q₁ d y = 1 := fun d => by
    fin_cases d <;> simp [q₁, Fin.sum_univ_two] <;> norm_num
  have h₂ : ∀ d, ∑ y, q₂ d y = 1 := fun d => by
    fin_cases d <;> simp [q₂, Fin.sum_univ_two] <;> norm_num
  have m₁ : ∀ y, 0 < mixture q₁ y := fun y => by
    fin_cases y <;> simp [mixture, q₁, Fin.sum_univ_two] <;> norm_num
  have m₂ : ∀ y, 0 < mixture q₂ y := fun y => by
    fin_cases y <;> simp [mixture, q₂, Fin.sum_univ_two] <;> norm_num
  refine ⟨?_, ?_, ?_, ⟨⟨![1 / 2, 1 / 2], by norm_num, ?_⟩, ?_⟩⟩
  · rw [(balancedEstimate_mean_variance q₁ h₁ π f fun y _ => m₁ y).2]
    simp [mixture, q₁, π, f, Fin.sum_univ_two]
    norm_num
  · rw [variance_weightedEstimate q₁ h₁]
    simp [q₁, π, f, Fin.sum_univ_two]
    norm_num
  · rw [(balancedEstimate_mean_variance q₂ h₂ π f fun y _ => m₂ y).2]
    simp [mixture, q₂, π, f, Fin.sum_univ_two]
    norm_num
  · rw [variance_weightedEstimate q₂ h₂]
    simp [q₂, π, f, Fin.sum_univ_two]
    norm_num
  · rintro v ⟨c, hc, rfl⟩
    rw [variance_weightedEstimate q₂ h₂]
    simp [q₂, π, f, Fin.sum_univ_two]
    nlinarith [sq_nonneg (c 0 - c 1)]

end Cslib.MachineLearning.Bandit.BalancedLoggers
