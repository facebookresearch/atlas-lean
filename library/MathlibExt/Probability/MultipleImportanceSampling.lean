/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.FiniteStatisticalDistance
public import MathlibExt.Analysis.Convex.NormalizeWeightsOrZero

/-!
# Combining draws from several laws

During training one keeps answers of several earlier checkpoints of a model, together with their
probabilities. How should they be combined to estimate a total of the current model, such as its
success rate? Weighting each answer only by the checkpoint that produced it can be very bad when
this checkpoint almost never gives the important answers. Under the share and sampling hypotheses
below, the combined estimate has an explicit mean and variance, and its variance can be compared
with that of the balance estimate.

Let $Y$ be a finite set of answers, $K$ a natural number of groups, and for each group $i$ let $n_i$
be a natural number of draws and $q_i$ weights on $Y$ with $\sum_y q_i(y) = 1$, a probability law
when they are nonnegative. Use product weights for the draws, $n_i$ from group $i$; for probability
laws this means independent sampling. Let $h : Y \to \mathbb{R}$ (for the current model $p$ and a
reward $f$, $h = p f$) and $J = \sum_y h(y)$. For weights $w_i(y)$ the combined estimate is $F_w =
\sum_i \frac{1}{n_i} \sum_{0 \le j < n_i} w_i(Y_{ij}) h(Y_{ij}) / q_i(Y_{ij})$, where a fraction
with denominator $0$ is read as $0$. The balance shares are $b_i(y) = n_i q_i(y) / \sum_k n_k
q_k(y)$. Means and variances are taken with the product weight $\prod_{i,j} q_i(Y_{ij})$ of the
draws; they are the usual ones when the $q_i$ are probability laws.

* `expectation_combined`: if $n_i \ge 1$ for every $i$, $\sum_i w_i(y) = 1$ whenever
  $h(y) \ne 0$, and $w_i(y) = 0$ whenever $q_i(y) = 0$, then $\mathbb{E}[F_w] = J$.
* `variance_combined`: if $w_i(y) = 0$ whenever $q_i(y) = 0$, then
  $\mathrm{Var}(F_w) = \sum_i \frac{1}{n_i} \bigl(\sum_y w_i(y)^2 h(y)^2 / q_i(y) -
  (\sum_y w_i(y) h(y))^2\bigr)$, for every $n$; a group with no draws contributes $0$.
* `balance_shares`: if $q_i \ge 0$, $n_i \ge 1$ for every $i$, and every $y$ with $h(y) \ne 0$
  has some $q_k(y) > 0$, then the balance shares sum to one where $h \ne 0$ and vanish where
  $q_i = 0$, and for draws $\omega$ with $q_i(\omega_{ij}) \ne 0$ the estimate is
  $\sum_{i,j} h(\omega_{ij}) / \sum_k n_k q_k(\omega_{ij})$: every draw is weighted by the
  mixture of the groups, whatever group produced it.
* `variance_balance_le`: if the $q_i$ are probability laws, $h \ge 0$, the shares $w$ are
  nonnegative, sum to one where $h \ne 0$ and vanish where $q_i = 0$, and $1 \le m \le n_i$ for
  every $i$, then
  $\mathrm{Var}(F_b) \le \mathrm{Var}(F_w) + (1/m - 1/N) J^2$ with $N = \sum_i n_i$.
* `two_checkpoints`: for $\delta>0$, weights $(1-\delta,\delta)$ and $(0,1)$ (probability laws when
  $\delta\le 1$), one draw each and $h=(0,1)$, shares $(0,1/2)$ for both groups give weighted
  variance $(1/\delta-1)/4$, while balance shares give $\delta(1-\delta)/(1+\delta)^2\le 1/8$.
* `two_checkpoints_unbounded`: in this example, for every real $R$ some $\delta \in (0, 1]$ makes
  the variance of the equal shares exceed that of the balance shares by more than $R$.

The estimate $F_w$ uses, for each draw, the shares at the drawn answer and its weight under the
group that produced it. The balance shares need in addition the weights $q_k(y)$ of each drawn
answer $y$ under every group, and nothing at the answers that are not drawn. The theorems assume
that the draws follow the fixed product law above; groups or laws chosen after looking at earlier
draws are not covered in general.

## Implementation notes

The draws are functions on the pairs $(i, j)$ with $j < n_i$, with the product weight of the
laws of their groups. The variance is a double sum of covariances, and the covariance of two
different draws is $0$. The comparison uses, at every unit, the inequality
$(\sum_i w_i)^2 / \sum_i n_i q_i \le \sum_i w_i^2 / (n_i q_i)$, and the same inequality for the
means of the groups.

## References

* E. Veach and L. J. Guibas, *Optimally Combining Sampling Techniques for Monte Carlo Rendering*,
  SIGGRAPH 1995, pp. 419–428: Section 3.2, the estimator (11) and its unbiasedness, the balance
  heuristic (12) and Theorem 1, p. 422; Appendix A, p. 428 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.MultipleImportanceSampling

open Finset MathlibExt.Probability.FiniteProbability

variable {K : ℕ} {Y : Type*} [Fintype Y]

/-- **Estimate that combines draws from several laws with shares.** Let $Y$ be a set, $K$ a natural
number, and for each group $i$ let $n_i$ be a natural number and $q_i : Y \to \mathbb{R}$ weights.
Let $w_i : Y \to \mathbb{R}$ be shares and $h : Y \to \mathbb{R}$ values. For draws $\omega$ that
assign a unit $\omega_{ij} \in Y$ to every pair $(i, j)$ with $j < n_i$, the estimate is
$$F_w(\omega) = \sum_{i, j} \frac{w_i(\omega_{ij})\, h(\omega_{ij})}{n_i\, q_i(\omega_{ij})},$$
where a fraction with denominator $0$ is read as $0$.

Source: the multiple importance sampling estimator, equation (11) in Section 3.2, p. 422, of E.
Veach and L. J. Guibas, *Optimally Combining Sampling Techniques for Monte Carlo Rendering*,
SIGGRAPH 1995, pp. 419–428 (not read; unverified). -/
noncomputable def combined (n : Fin K → ℕ) (q w : Fin K → Y → ℝ) (h : Y → ℝ)
    (ω : (Σ i, Fin (n i)) → Y) : ℝ :=
  ∑ s, w s.1 (ω s) * h (ω s) / (n s.1 * q s.1 (ω s))

/-- **Balance shares of several laws.** Let $Y$ be a set, $K$ a natural number, and for each group
$i$ let $n_i$ be a natural number and $q_i : Y \to \mathbb{R}$ weights. The balance share of the
group $a$ at $y \in Y$ is $b_a(y) = n_a q_a(y) / \sum_k n_k q_k(y)$, read as $0$ when the
denominator is $0$.

Source: the balance heuristic, equation (12), p. 422, of E. Veach and L. J. Guibas, *Optimally
Combining Sampling Techniques for Monte Carlo Rendering*, SIGGRAPH 1995, pp. 419–428 (not read;
unverified). -/
noncomputable def balance (n : Fin K → ℕ) (q : Fin K → Y → ℝ) (a : Fin K) (y : Y) : ℝ :=
  Convexity.StdSimplex.normalizeWeightsOrZero (fun k => (n k : ℝ) * q k y) a

/-! ### Product weights with one law per coordinate -/

-- Under the product weight with a law per coordinate, the expectation of a product of functions
-- of the coordinates is the product of the expectations.
private lemma expectation_prod_coord {ι : Type*} [Fintype ι] [DecidableEq ι] (p g : ι → Y → ℝ) :
    expectation (fun ω : ι → Y => ∏ s, p s (ω s)) (fun ω => ∏ s, g s (ω s)) =
      ∏ s, expectation (p s) (g s) := by
  simp only [expectation, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun s a => p s a * g s a).symm

-- Under the product weight, each coordinate has its own law.
private lemma expectation_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → Y → ℝ}
    (hp : ∀ s, ∑ y, p s y = 1) (t : ι) (f : Y → ℝ) :
    expectation (fun ω : ι → Y => ∏ s, p s (ω s)) (fun ω => f (ω t)) = expectation (p t) f := by
  have h := expectation_prod_coord p fun s a => if s = t then f a else 1
  rw [Fintype.prod_eq_single t fun s hs => by simp [hs, expectation_const (hp s)]] at h
  simpa [Fintype.prod_ite_eq'] using h

-- Under the product weight, functions of two different coordinates have a factored expectation.
private lemma expectation_coord_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → Y → ℝ}
    (hp : ∀ s, ∑ y, p s y = 1) {s t : ι} (hst : s ≠ t) (f g : Y → ℝ) :
    expectation (fun ω : ι → Y => ∏ k, p k (ω k)) (fun ω => f (ω s) * g (ω t)) =
      expectation (p s) f * expectation (p t) g := by
  have h := expectation_prod_coord p fun k a => if k = s then f a else if k = t then g a else 1
  have hL : ∀ ω : ι → Y,
      (∏ k, if k = s then f (ω k) else if k = t then g (ω k) else 1) = f (ω s) * g (ω t) := by
    intro ω
    rw [Fintype.prod_eq_mul s t hst fun k hk => by simp [hk.1, hk.2]]
    simp [hst.symm]
  have hR : (∏ k, expectation (p k) fun a => if k = s then f a else if k = t then g a else 1) =
      expectation (p s) f * expectation (p t) g := by
    rw [Fintype.prod_eq_mul s t hst fun k hk => by simp [hk.1, hk.2, expectation_const (hp k)]]
    simp [hst.symm]
  simp only [hL] at h
  rw [h, hR]

/-! ### Mean and variance -/

-- The mean of one term of group `i` under its law.
private lemma expectation_term {n : Fin K → ℕ} {q w : Fin K → Y → ℝ} {h : Y → ℝ}
    (hw0 : ∀ i y, q i y = 0 → w i y = 0) (i : Fin K) :
    expectation (q i) (fun y => w i y * h y / (n i * q i y)) =
      1 / (n i : ℝ) * ∑ y, w i y * h y := by
  rw [expectation, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hq : q i y = 0
  · simp [hq, hw0 i y hq]
  · rcases eq_or_ne (n i : ℝ) 0 with hn | hn
    · simp [hn]
    · field_simp

-- The mean of the square of one term of group `i` under its law.
private lemma expectation_term_sq {n : Fin K → ℕ} {q w : Fin K → Y → ℝ} {h : Y → ℝ} (i : Fin K) :
    expectation (q i) (fun y => w i y * h y / (n i * q i y) * (w i y * h y / (n i * q i y))) =
      1 / (n i : ℝ) ^ 2 * ∑ y, w i y ^ 2 * h y ^ 2 / q i y := by
  rw [expectation, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hq : q i y = 0
  · simp [hq]
  · rcases eq_or_ne (n i : ℝ) 0 with hn | hn
    · simp [hn]
    · field_simp

/-- **With at least one draw from each law, shares of the groups that sum to one at every unit of
nonzero value and vanish where their law has weight zero give an unbiased estimate of the total
value.** Let $Y$ be a finite set, $K$ a natural number, and for each group $i \in \{1, \dots, K\}$
let $n_i$ be a natural number and $q_i : Y \to \mathbb{R}$ weights with $\sum_y q_i(y) = 1$ (a
probability law when they are nonnegative). Each assignment $\omega$ of a unit $\omega_{ij}\in Y$ to
each draw $0\le j<n_i$ of group $i$ has weight $\prod_{i,j}q_i(\omega_{ij})$. For real functions
$h,w_i$ on $Y$, put $F_w(\omega)=\sum_{i,j}w_i(\omega_{ij})h(\omega_{ij})/(n_iq_i(\omega_{ij}))$,
with $x/0=0$. Assume $n_i \ge 1$ for every $i$, $\sum_i w_i(y) = 1$ for every $y$ with $h(y) \ne 0$,
and $w_i(y) = 0$ whenever $q_i(y) = 0$. Then the weighted mean of $F_w$ is $\sum_y h(y)$.

Source: the unbiasedness of the estimate (11) when every share vanishes where its law has weight
zero and the shares sum to one where the value is nonzero is in Section 3.2, p. 422, of E. Veach and
L. J. Guibas, *Optimally Combining Sampling Techniques for Monte Carlo Rendering*, SIGGRAPH 1995,
pp. 419–428 (not read; unverified). Derived here: this form for weights of sum one that may be
negative, with its proof. -/
theorem expectation_combined {n : Fin K → ℕ} {q w : Fin K → Y → ℝ} {h : Y → ℝ}
    (hq : ∀ a, ∑ y, q a y = 1) (hn : ∀ a, 1 ≤ n a) (hw : ∀ y, h y ≠ 0 → ∑ a, w a y = 1)
    (hw0 : ∀ a y, q a y = 0 → w a y = 0) :
    expectation (fun ω : (Σ a, Fin (n a)) → Y => ∏ s, q s.1 (ω s)) (combined n q w h) =
      ∑ y, h y := by
  have hp : ∀ s : (Σ i, Fin (n i)), ∑ y, q s.1 y = 1 := fun s => hq s.1
  have hF : combined n q w h = fun ω : (Σ i, Fin (n i)) → Y =>
      ∑ s, (fun (s : Σ i, Fin (n i)) (ω : (Σ i, Fin (n i)) → Y) =>
        w s.1 (ω s) * h (ω s) / (n s.1 * q s.1 (ω s))) s ω := by
    funext ω
    rfl
  rw [hF, expectation_sum,
    sum_congr rfl fun s _ => expectation_coord hp s (fun y => w s.1 y * h y / (n s.1 * q s.1 y))]
  simp only [expectation_term hw0]
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : ∀ i, (n i : ℝ) * (1 / (n i : ℝ) * ∑ y, w i y * h y) = ∑ y, w i y * h y := by
    intro i
    have : (n i : ℝ) ≠ 0 := by
      have := hn i
      positivity
    field_simp
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul]
  by_cases hy : h y = 0
  · simp [hy]
  · rw [hw y hy, one_mul]

/-- **Weighted variance of the combined estimate for independent draws from finite laws with shares
vanishing off their own support, with zero contribution from empty groups.** Let $Y$ be a finite
set, $K$ a natural number, and for each group $i \in \{1, \dots, K\}$ let $n_i$ be a natural number
and $q_i : Y \to \mathbb{R}$ weights with $\sum_y q_i(y) = 1$ (a probability law when they are
nonnegative). Each assignment $\omega$ of a unit $\omega_{ij}\in Y$ to each draw $0\le j<n_i$ of
group $i$ has weight $\prod_{i,j}q_i(\omega_{ij})$. For real functions $h,w_i$ on $Y$, put
$F_w(\omega)=\sum_{i,j}w_i(\omega_{ij})h(\omega_{ij})/(n_iq_i(\omega_{ij}))$, with all fractions of
denominator zero read as zero. Assume $w_i(y) = 0$ whenever $q_i(y) = 0$. Then the weighted variance
of $F_w$ is $$\sum_i \frac{1}{n_i} \Bigl(\sum_y \frac{w_i(y)^2 h(y)^2}{q_i(y)} - \Bigl(\sum_y w_i(y)
h(y)\Bigr)^2\Bigr).$$ When the weights $q_i$ are nonnegative, this is the variance under independent
draws.

Source: for independent draws from probability laws, the variance of the estimate as the sum of the
variances of the single draws, the covariances of different draws being zero, is derived in Appendix
A, p. 428, of E. Veach and L. J. Guibas, *Optimally Combining Sampling Techniques for Monte Carlo
Rendering*, SIGGRAPH 1995, pp. 419–428 (not read; unverified). Derived here: this form for weights
of sum one that may be negative and for groups with no draws, with its proof. -/
theorem variance_combined {n : Fin K → ℕ} {q w : Fin K → Y → ℝ} {h : Y → ℝ}
    (hq : ∀ a, ∑ y, q a y = 1) (hw0 : ∀ a y, q a y = 0 → w a y = 0) :
    variance (fun ω : (Σ a, Fin (n a)) → Y => ∏ s, q s.1 (ω s)) (combined n q w h) =
      ∑ a, 1 / (n a : ℝ) * (∑ y, w a y ^ 2 * h y ^ 2 / q a y - (∑ y, w a y * h y) ^ 2) := by
  have hp : ∀ s : (Σ i, Fin (n i)), ∑ y, q s.1 y = 1 := fun s => hq s.1
  have h1 : ∑ ω : (Σ a, Fin (n a)) → Y, ∏ s, q s.1 (ω s) = 1 :=
    FiniteStatisticalDistance.sum_productMass_eq_one (A := fun _ => Y)
      (p := fun s : (Σ a, Fin (n a)) => q s.1) hp
  set c : Fin K → Y → ℝ := fun i y => w i y * h y / (n i * q i y) with hc
  have hF : combined n q w h = fun ω : (Σ i, Fin (n i)) → Y =>
      ∑ s, (1 : ℝ) * (fun (s : Σ i, Fin (n i)) (ω : (Σ i, Fin (n i)) → Y) => c s.1 (ω s)) s ω := by
    funext ω
    simp only [combined, one_mul, hc]
  rw [← covariance_self, hF, covariance_sum_mul_sum]
  have hcov : ∀ s t : (Σ i, Fin (n i)),
      covariance (fun ω : (Σ i, Fin (n i)) → Y => ∏ k, q k.1 (ω k)) (fun ω => c s.1 (ω s))
        (fun ω => c t.1 (ω t)) =
      if s = t then 1 / (n s.1 : ℝ) ^ 2 *
        (∑ y, w s.1 y ^ 2 * h y ^ 2 / q s.1 y - (∑ y, w s.1 y * h y) ^ 2) else 0 := by
    intro s t
    rw [covariance_eq_sub h1]
    split_ifs with hst
    · subst hst
      have e1 := expectation_coord hp s (fun y => c s.1 y * c s.1 y)
      have e2 := expectation_coord hp s (c s.1)
      rw [e1, e2, hc, expectation_term_sq, expectation_term hw0]
      ring
    · rw [expectation_coord_mul hp hst, expectation_coord hp, expectation_coord hp]
      ring
  simp only [hcov, one_mul, sum_ite_eq, mem_univ, ite_true]
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  rcases eq_or_ne (n i : ℝ) 0 with hn | hn
  · simp [hn]
  · field_simp

/-! ### The balance shares -/

omit [Fintype Y] in
/-- **For nonnegative group weights $q_i$ and positive counts $n_i$, balance shares $n_i
q_i(y)/\sum_k n_k q_k(y)$ give the mixture formula when the groups cover all nonzero values and
every draw has positive weight in its own group.** Let $Y$ be a set, $K$ a natural number, and for
each group $i$ let $n_i \ge 1$ be a natural number and $q_i : Y \to \mathbb{R}$ nonnegative. Let $h
: Y \to \mathbb{R}$ be such that every $y$ with $h(y) \ne 0$ has $q_k(y) > 0$ for some $k$, and let
$b_i(y) = n_i q_i(y) / \sum_k n_k q_k(y)$, where here and below a fraction with denominator $0$ is
read as $0$. Then:

1. $\sum_i b_i(y) = 1$ for every $y$ with $h(y) \ne 0$;
2. $b_i(y) = 0$ whenever $q_i(y) = 0$;
3. for every assignment of a unit $\omega_{ij} \in Y$ to each pair $(i,j)$ with $0 \le j < n_i$ such
   that $q_i(\omega_{ij}) \ne 0$ for all of them, $$\sum_{i,j} \frac{b_i(\omega_{ij})
   h(\omega_{ij})}{n_i q_i(\omega_{ij})} = \sum_{i,j} \frac{h(\omega_{ij})}{\sum_k n_k
   q_k(\omega_{ij})}.$$

Source: the balance shares are the balance heuristic, equation (12), p. 422, of E. Veach and L. J.
Guibas, *Optimally Combining Sampling Techniques for Monte Carlo Rendering*, SIGGRAPH 1995, pp.
419–428, where item 3, that the term of a draw does not depend on the group that produced it, is
noted (not read; unverified). Derived here: items 1 and 2, and item 3 for nonnegative weights that
need not sum to one, with their proofs. -/
theorem balance_shares {n : Fin K → ℕ} {q : Fin K → Y → ℝ} {h : Y → ℝ}
    (hq0 : ∀ a y, 0 ≤ q a y) (hn : ∀ a, 1 ≤ n a) (hcov : ∀ y, h y ≠ 0 → ∃ k, 0 < q k y) :
    (∀ y, h y ≠ 0 → ∑ a, balance n q a y = 1) ∧ (∀ a y, q a y = 0 → balance n q a y = 0) ∧
    ∀ ω : (Σ a, Fin (n a)) → Y, (∀ s, q s.1 (ω s) ≠ 0) →
      combined n q (balance n q) h ω = ∑ s, h (ω s) / ∑ k, (n k : ℝ) * q k (ω s) := by
  have hnpos : ∀ i, (0 : ℝ) < n i := fun i => Nat.cast_pos.2 (by have := hn i; omega)
  refine ⟨fun y hy => ?_, fun i y hqy => by
    simp [balance, Convexity.StdSimplex.normalizeWeightsOrZero_eq_div, hqy], fun ω hω => ?_⟩
  · obtain ⟨k, hk⟩ := hcov y hy
    have hM : 0 < ∑ k, (n k : ℝ) * q k y :=
      lt_of_lt_of_le (mul_pos (hnpos k) hk)
        (single_le_sum (f := fun j => (n j : ℝ) * q j y)
          (fun j _ => mul_nonneg (hnpos j).le (hq0 j y)) (mem_univ k))
    exact Convexity.StdSimplex.sum_normalizeWeightsOrZero hM.ne'
  · simp only [combined, balance, Convexity.StdSimplex.normalizeWeightsOrZero_eq_div]
    refine sum_congr rfl fun s _ => ?_
    have hn' : (n s.1 : ℝ) ≠ 0 := (hnpos s.1).ne'
    have hq' := hω s
    by_cases hM : ∑ k, (n k : ℝ) * q k (ω s) = 0
    · simp [hM]
    · field_simp

/-! ### Never much worse -/

/-- **For independent draws from finite laws and nonnegative values of total $J$, the balance
estimate has variance at most $(1/m-1/N)J^2$ above that for nonnegative shares summing to one at
nonzero values and vanishing off their own support, where $N$ is the total draw count, each group
has at least $m \ge 1$ draws and $1/0=0$.** Let $Y$ be a finite set, $K$ a natural number, and for
each group $i$ let $n_i$ be a natural number and $q_i$ a probability law on $Y$. Draw independently
$n_i$ times from $q_i$ for every $i$. Let $h : Y \to \mathbb{R}$ be nonnegative, and let $w_i : Y
\to \mathbb{R}$ be nonnegative shares: $\sum_i w_i(y) = 1$ for every $y$ with $h(y) \ne 0$, and
$w_i(y) = 0$ whenever $q_i(y) = 0$. Let $F_w = \sum_{i,j} w_i(Y_{ij}) h(Y_{ij}) / (n_i q_i(Y_{ij}))$
and let $F_b$ be the same estimate for the shares $b_i(y) = n_i q_i(y) / \sum_k n_k q_k(y)$, where a
fraction with denominator $0$ is read as $0$. Let $m \ge 1$ be a natural number with $m \le n_i$ for
every $i$, and $N = \sum_i n_i$. Then $$\mathrm{Var}(F_b) \le \mathrm{Var}(F_w) + \Bigl(\frac1m -
\frac1N\Bigr) \Bigl(\sum_y h(y)\Bigr)^2.$$

Source: for nonnegative values and nonnegative shares that sum to one where the value is nonzero,
the bound with $m = \min_i n_i$ is Theorem 1, p. 422, of E. Veach and L. J. Guibas, *Optimally
Combining Sampling Techniques for Monte Carlo Rendering*, SIGGRAPH 1995, pp. 419–428, with its proof
in Appendix A, p. 428 (not read; unverified). Derived here: the bound for every integer $m$ with $1
\le m \le n_i$ for all $i$, without a condition that there be a group, with its proof. -/
theorem variance_balance_le {n : Fin K → ℕ} {q w : Fin K → Y → ℝ} {h : Y → ℝ}
    (hq0 : ∀ a y, 0 ≤ q a y) (hq : ∀ a, ∑ y, q a y = 1) (hh : ∀ y, 0 ≤ h y)
    (hw0' : ∀ a y, 0 ≤ w a y) (hw : ∀ y, h y ≠ 0 → ∑ a, w a y = 1)
    (hw0 : ∀ a y, q a y = 0 → w a y = 0) {m : ℕ} (hm : 1 ≤ m) (hmn : ∀ a, m ≤ n a) :
    variance (fun ω : (Σ a, Fin (n a)) → Y => ∏ s, q s.1 (ω s)) (combined n q (balance n q) h) ≤
      variance (fun ω : (Σ a, Fin (n a)) → Y => ∏ s, q s.1 (ω s)) (combined n q w h) +
        (1 / (m : ℝ) - 1 / ∑ a, (n a : ℝ)) * (∑ y, h y) ^ 2 := by
  have hn : ∀ i, 1 ≤ n i := fun i => hm.trans (hmn i)
  have hnpos : ∀ i, (0 : ℝ) < n i := fun i => Nat.cast_pos.2 (by have := hn i; omega)
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  -- Every unit of nonzero value is charged by some group.
  have hcov : ∀ y, h y ≠ 0 → ∃ k, 0 < q k y := by
    intro y hy
    by_contra hno
    push Not at hno
    have hz : ∀ i, w i y = 0 := fun i => hw0 i y (le_antisymm (hno i) (hq0 i y))
    have := hw y hy
    simp [hz] at this
  obtain ⟨hbal1, hbal0, -⟩ := balance_shares hq0 hn hcov
  rw [variance_combined hq hbal0, variance_combined hq hw0]
  simp only [mul_sub, sum_sub_distrib]
  set J := ∑ y, h y with hJ
  -- The first parts: the balance shares give the least value at every unit.
  have hA : ∑ i, 1 / (n i : ℝ) * ∑ y, balance n q i y ^ 2 * h y ^ 2 / q i y ≤
      ∑ i, 1 / (n i : ℝ) * ∑ y, w i y ^ 2 * h y ^ 2 / q i y := by
    simp only [mul_sum]
    rw [sum_comm, sum_comm (f := fun i y => 1 / (n i : ℝ) * (w i y ^ 2 * h y ^ 2 / q i y))]
    refine sum_le_sum fun y _ => ?_
    by_cases hy : h y = 0
    · simp [hy]
    obtain ⟨k, hk⟩ := hcov y hy
    set M := ∑ k, (n k : ℝ) * q k y with hM
    have hMpos : 0 < M :=
      lt_of_lt_of_le (mul_pos (hnpos k) hk)
        (single_le_sum (f := fun j => (n j : ℝ) * q j y)
          (fun j _ => mul_nonneg (hnpos j).le (hq0 j y)) (mem_univ k))
    have hL : ∑ i, 1 / (n i : ℝ) * (balance n q i y ^ 2 * h y ^ 2 / q i y) = h y ^ 2 / M := by
      have e : ∀ i, 1 / (n i : ℝ) * (balance n q i y ^ 2 * h y ^ 2 / q i y) =
          (n i : ℝ) * q i y * (h y ^ 2 / M ^ 2) := by
        intro i
        simp only [balance, Convexity.StdSimplex.normalizeWeightsOrZero_eq_div, ← hM]
        by_cases hqi : q i y = 0
        · simp [hqi]
        · have := (hnpos i).ne'
          field_simp
      rw [sum_congr rfl fun i _ => e i, ← sum_mul, ← hM]
      field_simp
    set S := univ.filter (fun i => 0 < q i y) with hS
    have hpos_of_ne : ∀ i, q i y ≠ 0 → 0 < q i y := fun i hi =>
      lt_of_le_of_ne (hq0 i y) (Ne.symm hi)
    have hR : ∑ i, 1 / (n i : ℝ) * (w i y ^ 2 * h y ^ 2 / q i y) =
        h y ^ 2 * ∑ i ∈ S, w i y ^ 2 / ((n i : ℝ) * q i y) := by
      rw [mul_sum, hS, sum_filter_of_ne]
      · refine sum_congr rfl fun i _ => ?_
        ring
      · intro i _ hi
        apply hpos_of_ne
        intro hqi
        simp [hqi] at hi
    have hwS : ∑ i ∈ S, w i y = 1 := by
      rw [hS, sum_filter_of_ne, hw y hy]
      intro i _ hi
      exact hpos_of_ne i fun hqi => hi (hw0 i y hqi)
    have hMS : ∑ i ∈ S, (n i : ℝ) * q i y = M := by
      rw [hS, sum_filter_of_ne]
      intro i _ hi
      exact hpos_of_ne i fun hqi => hi (by simp [hqi])
    have htitu := sq_sum_div_le_sum_sq_div S (fun i => w i y)
      (g := fun i => (n i : ℝ) * q i y) fun i hi => mul_pos (hnpos i) (mem_filter.1 hi).2
    rw [hwS, hMS, one_pow] at htitu
    rw [hL, hR, div_eq_mul_one_div (h y ^ 2)]
    exact mul_le_mul_of_nonneg_left htitu (sq_nonneg _)
  -- The second part of the balance shares is at least `J² / N`.
  have hB : J ^ 2 / ∑ i, (n i : ℝ) ≤
      ∑ i, 1 / (n i : ℝ) * (∑ y, balance n q i y * h y) ^ 2 := by
    have hsum : ∑ i, ∑ y, balance n q i y * h y = J := by
      rw [sum_comm, hJ]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_mul]
      by_cases hy : h y = 0
      · simp [hy]
      · rw [hbal1 y hy, one_mul]
    have htitu := sq_sum_div_le_sum_sq_div univ (fun i => ∑ y, balance n q i y * h y)
      (g := fun i => (n i : ℝ)) fun i _ => hnpos i
    rw [hsum] at htitu
    refine htitu.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    ring
  -- The second part of the shares `w` is at most `J² / m`.
  have hC : ∑ i, 1 / (n i : ℝ) * (∑ y, w i y * h y) ^ 2 ≤ J ^ 2 / m := by
    have hsum : ∑ i, ∑ y, w i y * h y = J := by
      rw [sum_comm, hJ]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_mul]
      by_cases hy : h y = 0
      · simp [hy]
      · rw [hw y hy, one_mul]
    have hμ : ∀ i, 0 ≤ ∑ y, w i y * h y := fun i =>
      sum_nonneg fun y _ => mul_nonneg (hw0' i y) (hh y)
    calc ∑ i, 1 / (n i : ℝ) * (∑ y, w i y * h y) ^ 2
        ≤ ∑ i, 1 / (m : ℝ) * (∑ y, w i y * h y) ^ 2 := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact one_div_le_one_div_of_le hmpos (by exact_mod_cast hmn i)
      _ = 1 / (m : ℝ) * ∑ i, (∑ y, w i y * h y) ^ 2 := by rw [mul_sum]
      _ ≤ 1 / (m : ℝ) * (∑ i, ∑ y, w i y * h y) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg fun i _ => hμ i)
            (by positivity)
      _ = J ^ 2 / m := by rw [hsum]; ring
  have hsplit : (1 / (m : ℝ) - 1 / ∑ i, (n i : ℝ)) * J ^ 2 =
      J ^ 2 / m - J ^ 2 / ∑ i, (n i : ℝ) := by ring
  rw [hsplit]
  linarith

/-! ### Two checkpoints -/

/-- **Weights of the two groups of the example of combined draws.** For a real number $\delta$, on
two answers, the first group has the weights $(1 - \delta, \delta)$ and the second the weights $(0,
1)$; they are probability laws when $0 \le \delta \le 1$.

Source: introduced here. -/
noncomputable def twoLaws (δ : ℝ) : Fin 2 → Fin 2 → ℝ := ![![1 - δ, δ], ![0, 1]]

/-- **Equal shares of the example of combined draws.** On two answers and two groups, the share of
each group is $0$ at the first answer and $1/2$ at the second.

Source: introduced here. -/
noncomputable def halfShares : Fin 2 → Fin 2 → ℝ := ![![0, 1 / 2], ![0, 1 / 2]]

/-- **Values of the example of combined draws.** On two answers, the value is $0$ at the first and
$1$ at the second.

Source: introduced here. -/
noncomputable def secondAnswer : Fin 2 → ℝ := ![0, 1]

/-- **For two groups with weights $(1-\delta,\delta)$ and $(0,1)$, $\delta>0$, one draw each and
values $(0,1)$, the weighted variance is $(1/\delta-1)/4$ for equal shares at the second answer and
at most $1/8$ for balance shares.** Let $\delta > 0$. On two answers, take the weights $(1 - \delta,
\delta)$ for the first group and $(0, 1)$ for the second, one draw from each, and the values $h =
(0, 1)$. With the shares $1/2$ and $1/2$ at the second answer (and $0$ at the first), the estimate
has weighted variance $(1/\delta - 1)/4$; with the shares $\delta/(1 + \delta)$ and $1/(1 + \delta)$
of the mixture, it has weighted variance $\delta(1 - \delta)/(1 + \delta)^2$, and this number is at
most $1/8$. For $\delta \le 1$ the weights are probability laws and these are variances.

Source: derived here. -/
theorem two_checkpoints {δ : ℝ} (hδ0 : 0 < δ) :
    variance (fun ω : (Σ _ : Fin 2, Fin 1) → Fin 2 => ∏ s, twoLaws δ s.1 (ω s))
        (combined (fun _ => 1) (twoLaws δ) halfShares secondAnswer) = (1 / δ - 1) / 4 ∧
    variance (fun ω : (Σ _ : Fin 2, Fin 1) → Fin 2 => ∏ s, twoLaws δ s.1 (ω s))
        (combined (fun _ => 1) (twoLaws δ) (balance (fun _ => 1) (twoLaws δ)) secondAnswer) =
      δ * (1 - δ) / (1 + δ) ^ 2 ∧
    δ * (1 - δ) / (1 + δ) ^ 2 ≤ 1 / 8 := by
  have hq : ∀ i, ∑ y, twoLaws δ i y = 1 := by
    intro i
    fin_cases i <;> simp [twoLaws, Fin.sum_univ_two]
  have hw0 : ∀ i y, twoLaws δ i y = 0 → halfShares i y = 0 := by
    intro i y hy
    fin_cases i <;> fin_cases y <;> simp_all [twoLaws, halfShares]
  have hb0 : ∀ i y, twoLaws δ i y = 0 → balance (fun _ => 1) (twoLaws δ) i y = 0 := by
    intro i y hy
    simp [balance, Convexity.StdSimplex.normalizeWeightsOrZero_eq_div, hy]
  refine ⟨?_, ?_, ?_⟩
  · rw [variance_combined hq hw0]
    simp [Fin.sum_univ_two, twoLaws, halfShares, secondAnswer]
    field_simp
    ring
  · rw [variance_combined hq hb0]
    simp [Fin.sum_univ_two, twoLaws, secondAnswer, balance,
      Convexity.StdSimplex.normalizeWeightsOrZero_eq_div]
    have h1 : (1 + δ) ≠ 0 := by linarith
    have h2 : (δ + 1) ≠ 0 := by linarith
    field_simp
    ring
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (3 * δ - 1)]

/-- **In the example with two groups of one draw, the variance of equal shares exceeds that of the
shares proportional to the two laws by more than any given number for some $\delta \in (0, 1]$.**
On two answers, take the probability laws $(1 - \delta, \delta)$ and $(0, 1)$, one draw from each,
and the values $h = (0, 1)$. For every real number $R$ there is $\delta$ with $0 < \delta \le 1$
such that the variance of the estimate with the shares $1/2$ and $1/2$ at the second answer (and
$0$ at the first) exceeds by more than $R$ the variance of the estimate with the shares
$\delta/(1 + \delta)$ and $1/(1 + \delta)$, where a fraction with denominator $0$ is read as $0$.

Source: derived here. -/
theorem two_checkpoints_unbounded (R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      variance (fun ω : (Σ _ : Fin 2, Fin 1) → Fin 2 => ∏ s, twoLaws δ s.1 (ω s))
          (combined (fun _ => 1) (twoLaws δ) (balance (fun _ => 1) (twoLaws δ)) secondAnswer) +
        R <
      variance (fun ω : (Σ _ : Fin 2, Fin 1) → Fin 2 => ∏ s, twoLaws δ s.1 (ω s))
        (combined (fun _ => 1) (twoLaws δ) halfShares secondAnswer) := by
  have hpos : 0 < 4 * |R| + 2 := by positivity
  refine ⟨1 / (4 * |R| + 2), by positivity, ?_, ?_⟩
  · rw [div_le_one hpos]
    linarith [abs_nonneg R]
  · obtain ⟨h1, h2, h3⟩ := two_checkpoints (δ := 1 / (4 * |R| + 2)) (by positivity)
    rw [h1, h2]
    have hinv : 1 / (1 / (4 * |R| + 2)) = 4 * |R| + 2 := by
      rw [one_div_one_div]
    rw [hinv]
    linarith [le_abs_self R]

end MathlibExt.Probability.MultipleImportanceSampling
