/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteProbability

/-!
# Estimates from the distinct units of several draws

A model that can compute the probability of each of its answers is asked $n$ times, and each answer
is checked. The usual estimate of the probability of success is the share of right answers. When
the same answer comes several times its probability is known: can it be used? Three estimates of a
weighted total from $n$ independent draws are compared; two of them use each distinct unit drawn
once, weighted by its known probability.

Let $Y$ be a finite set of units, $p$ a probability law on $Y$, $r : Y \to \mathbb{R}$ a value
(in the reading above, $r(y) = 1$ for a right answer and $0$ otherwise), and
$J = \sum_y p(y) r(y)$ the target. Draw $Y_1, \dots, Y_n$ independently from $p$, let $D$ be the
set of the distinct units drawn, and $a(y) = 1 - (1 - p(y))^n$. The estimates are the mean
$M = \frac1n \sum_i r(Y_i)$, the covered part $C = \sum_{y \in D} p(y) r(y)$, and the reweighted
estimate $H = \sum_{y \in D} p(y) r(y) / a(y)$, where a fraction with denominator $0$ is read as
$0$.

* `drawn_probabilities`: for real weights $p$ of sum one (not necessarily nonnegative) and every
  $n$, the total weight of the draws that contain $y$ is $a(y)$, and for $y \ne z$ that of the
  draws that contain both is $1 - (1 - p(y))^n - (1 - p(z))^n + (1 - p(y) - p(z))^n$. For a law
  these are probabilities.
* `coveredPart_le`: for $p \ge 0$ and $r \ge 0$, $C \le J$ for every sequence of draws.
* `expectation_coveredPart`: for weights of sum one and every $r$ and $n$,
  $J - \mathbb{E}[C] = \sum_y p(y) r(y) (1 - p(y))^n$.
* `expectation_reweighted`: for a law $p$, every $r$ and $n \ge 1$, $\mathbb{E}[H] = J$.
* `variance_reweighted_le`: for a law $p$, $r \ge 0$ and every $n$,
  $\mathrm{Var}(H) \le \sum_y p(y)^2 r(y)^2 (1 - p(y))^n / (1 - (1 - p(y))^n)$.
* `variance_sampleMean_draws`: for weights of sum one, every $r$ and $n$,
  $\mathrm{Var}(M) = \mathrm{Var}_p(r) / n$.
* `one_right_answer`: for a law $p$, $n \ge 1$ and $r$ the indicator of one unit $y_0$ of
  probability $q = p(y_0)$, $\mathrm{Var}(H) = q^2 (1 - q)^n / (1 - (1 - q)^n)$ and
  $\mathrm{Var}(M) = q (1 - q) / n$, so $\mathrm{Var}(H) \le \mathrm{Var}(M)$, with equality
  exactly when $n = 1$, $q = 0$ or $q = 1$.
* `all_right`: for a law $p$ with two units of positive probability, $n \ge 2$ and $r = 1$, the
  mean $M$ equals $J = 1$ for every sequence of draws, while $\mathrm{Var}(H) > 0$. So the
  reweighted estimate is not always better than the mean.

Probabilities are exact and checks have no noise.

## Implementation notes

The draws are sequences $\omega : \{0, \dots, n - 1\} \to Y$ with the weight $\prod_i p(\omega_i)$.
The covered part and the reweighted estimate are sums of the indicators that units are drawn,
weighted by constants, so their means and variances follow from the inclusion probabilities and from
the bilinearity of the covariance. Two different units are drawn together at most as often as if
they were drawn independently, because $0 \le 1 - p(y) - p(z) \le (1 - p(y))(1 - p(z))$; this makes
the off-diagonal terms of the variance nonpositive when $r \ge 0$.

## References

* D. G. Horvitz and D. J. Thompson, *A generalization of sampling without replacement from a finite
  universe*, Journal of the American Statistical Association 47(260) (1952), 663-685 (not read;
  unverified).
* M. H. Hansen and W. N. Hurwitz, *On the theory of sampling from finite populations*, Annals of
  Mathematical Statistics 14, 1943 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Sampling.DistinctDraws

open Finset MathlibExt.Probability.FiniteProbability

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
/-- **Probability that a unit is among $n$ draws.** For a finite set $Y$, $p : Y \to \mathbb{R}$, a
natural number $n$ and $y \in Y$, the number $1 - (1 - p(y))^n$; when $p$ is a probability law it is
the probability that $y$ appears among $n$ independent draws from $p$.

Source: introduced here as notation. -/
noncomputable def drawnProb (p : Y → ℝ) (n : ℕ) (y : Y) : ℝ := 1 - (1 - p y) ^ n

/-- **Covered part of a sequence of draws.** Let $Y$ be a finite set and $p : Y \to \mathbb{R}$; a
sequence of $n$ draws is $\omega = (\omega_1, \dots, \omega_n) \in Y^n$, and $D(\omega)$ is the set
of the units that appear in it. For $r : Y \to \mathbb{R}$, the covered part of $\omega$ is $\sum_{y
\in D(\omega)} p(y) r(y)$.

Source: introduced here as notation. -/
noncomputable def coveredPart (p r : Y → ℝ) {n : ℕ} (ω : Fin n → Y) : ℝ :=
  ∑ y ∈ univ.image ω, p y * r y

/-- **Reweighted estimate from the distinct units drawn.** Let $Y$ be a finite set and $p : Y \to
\mathbb{R}$; a sequence of $n$ draws is $\omega = (\omega_1, \dots, \omega_n) \in Y^n$, and
$D(\omega)$ is the set of the units that appear in it. For $r : Y \to \mathbb{R}$, the estimate is
$\sum_{y \in D(\omega)} p(y) r(y) / (1 - (1 - p(y))^n)$, where a fraction with denominator $0$ is
read as $0$.

Source: the Horvitz–Thompson total of the values $p(y) r(y)$ for the design of the distinct units
drawn: D. G. Horvitz and D. J. Thompson, *A generalization of sampling without replacement from a
finite universe*, Journal of the American Statistical Association 47(260) (1952), 663-685 (not read;
unverified). -/
noncomputable def reweighted (p r : Y → ℝ) {n : ℕ} (ω : Fin n → Y) : ℝ :=
  ∑ y ∈ univ.image ω, p y * r y / drawnProb p n y

/-! ### Inclusion probabilities -/

-- The indicator that `y` is drawn.
private noncomputable def ind {n : ℕ} (y : Y) (ω : Fin n → Y) : ℝ :=
  if y ∈ univ.image ω then 1 else 0

-- A sum over the distinct units drawn, as a sum of indicators.
private lemma sum_image_eq {n : ℕ} (c : Y → ℝ) (ω : Fin n → Y) :
    ∑ y ∈ univ.image ω, c y = ∑ y, c y * ind y ω := by
  simp only [ind, mul_ite, mul_one, mul_zero]
  rw [sum_ite_mem, univ_inter]

omit [Fintype Y] in
-- The indicator that `y` is drawn is one minus the product of the indicators that each draw
-- differs from `y`.
private lemma ind_eq {n : ℕ} (y : Y) (ω : Fin n → Y) :
    ind y ω = 1 - ∏ i, (if ω i = y then (0 : ℝ) else 1) := by
  by_cases h : y ∈ univ.image ω
  · obtain ⟨i, -, hi⟩ := mem_image.1 h
    rw [prod_eq_zero (mem_univ i) (by simp [hi])]
    simp [ind, h]
  · have : ∀ i, ω i ≠ y := fun i hi => h (mem_image.2 ⟨i, mem_univ i, hi⟩)
    simp [ind, h, this]

-- Under `p`, a unit differs from `y` with probability `1 - p(y)`.
private lemma expectation_ne {p : Y → ℝ} (hp : ∑ y, p y = 1) (y : Y) :
    expectation p (fun a => if a = y then (0 : ℝ) else 1) = 1 - p y := by
  have h : ∀ a, p a * (if a = y then (0 : ℝ) else 1) = p a - if a = y then p a else 0 := by
    intro a
    split_ifs <;> simp
  simp only [expectation, h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, hp]

-- Under `p`, a unit differs from two different units `y` and `z` with probability
-- `1 - p(y) - p(z)`.
private lemma expectation_ne_ne {p : Y → ℝ} (hp : ∑ y, p y = 1) {y z : Y} (hyz : y ≠ z) :
    expectation p (fun a => (if a = y then (0 : ℝ) else 1) * (if a = z then (0 : ℝ) else 1)) =
      1 - p y - p z := by
  have h : ∀ a, p a * ((if a = y then (0 : ℝ) else 1) * (if a = z then (0 : ℝ) else 1)) =
      p a - (if a = y then p a else 0) - (if a = z then p a else 0) := by
    intro a
    by_cases hy : a = y
    · subst hy
      simp [hyz]
    · by_cases hz : a = z
      · subst hz
        simp [hy]
      · simp [hy, hz]
  simp only [expectation, h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, hp]

-- The probability that `y` is drawn.
private lemma expectation_ind {p : Y → ℝ} (hp : ∑ y, p y = 1) (n : ℕ) (y : Y) :
    expectation (fun ω : Fin n → Y => ∏ i, p (ω i)) (ind y) = drawnProb p n y := by
  have h1 : ∑ ω : Fin n → Y, ∏ i, p (ω i) = 1 := sum_pi_prod_eq_one hp
  simp only [funext (ind_eq y)]
  rw [expectation_sub, expectation_const h1,
    expectation_pi_prod p (fun _ a => if a = y then (0 : ℝ) else 1), expectation_ne hp, prod_const,
    card_univ, Fintype.card_fin, drawnProb]

-- The probability that two different units are both drawn.
private lemma expectation_ind_mul {p : Y → ℝ} (hp : ∑ y, p y = 1) (n : ℕ) {y z : Y}
    (hyz : y ≠ z) :
    expectation (fun ω : Fin n → Y => ∏ i, p (ω i)) (fun ω => ind y ω * ind z ω) =
      1 - (1 - p y) ^ n - (1 - p z) ^ n + (1 - p y - p z) ^ n := by
  have h1 : ∑ ω : Fin n → Y, ∏ i, p (ω i) = 1 := sum_pi_prod_eq_one hp
  have hprod : ∀ ω : Fin n → Y, ind y ω * ind z ω =
      1 - ∏ i, (if ω i = y then (0 : ℝ) else 1) - ∏ i, (if ω i = z then (0 : ℝ) else 1) +
        ∏ i, ((if ω i = y then (0 : ℝ) else 1) * (if ω i = z then (0 : ℝ) else 1)) := by
    intro ω
    rw [ind_eq, ind_eq, prod_mul_distrib]
    ring
  simp only [hprod]
  rw [expectation_add, expectation_sub, expectation_sub, expectation_const h1,
    expectation_pi_prod p (fun _ a => if a = y then (0 : ℝ) else 1),
    expectation_pi_prod p (fun _ a => if a = z then (0 : ℝ) else 1),
    expectation_pi_prod p (fun _ a => (if a = y then (0 : ℝ) else 1) *
      (if a = z then (0 : ℝ) else 1)),
    expectation_ne hp, expectation_ne hp, expectation_ne_ne hp hyz]
  simp only [prod_const, card_univ, Fintype.card_fin]

/-- **For real weights $p$ of sum one on a finite set, the sequences of $n$ draws that contain a
unit $y$ have the total weight $1 - (1 - p(y))^n$, and those that contain two different units $y$
and $z$ the total weight $1 - (1 - p(y))^n - (1 - p(z))^n + (1 - p(y) - p(z))^n$.** Let $Y$ be a
finite set, $p : Y \to \mathbb{R}$ with $\sum_y p(y) = 1$, $n$ a natural number and $y, z \in Y$,
and give each sequence of draws $\omega = (\omega_1, \dots, \omega_n) \in Y^n$ the weight $\prod_i
p(\omega_i)$. Then:

1. the total weight of the sequences in which $y$ appears is $1 - (1 - p(y))^n$;
2. if $y \ne z$, the total weight of the sequences in which both $y$ and $z$ appear is $1 - (1 -
   p(y))^n - (1 - p(z))^n + (1 - p(y) - p(z))^n$.

When $p$ is nonnegative these are the probabilities that $n$ independent draws from $p$ contain $y$,
and contain both $y$ and $z$.

Source: derived here. -/
theorem drawn_probabilities {p : Y → ℝ} (hp : ∑ y, p y = 1) (n : ℕ) (y z : Y) :
    expectation (fun ω : Fin n → Y => ∏ i, p (ω i))
        (fun ω => if y ∈ univ.image ω then 1 else 0) = drawnProb p n y ∧
    (y ≠ z → expectation (fun ω : Fin n → Y => ∏ i, p (ω i))
        (fun ω => if y ∈ univ.image ω ∧ z ∈ univ.image ω then 1 else 0) =
      1 - (1 - p y) ^ n - (1 - p z) ^ n + (1 - p y - p z) ^ n) := by
  refine ⟨expectation_ind hp n y, fun hyz => ?_⟩
  rw [← expectation_ind_mul hp n hyz]
  congr 1
  funext ω
  simp only [ind]
  split_ifs <;> simp_all

/-! ### Facts on the law -/

omit [DecidableEq Y] in
-- Each weight of a law is at most one.
private lemma le_one {p : Y → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp : ∑ y, p y = 1) (y : Y) : p y ≤ 1 :=
  hp ▸ single_le_sum (fun y _ => hp0 y) (mem_univ y)

omit [DecidableEq Y] in
-- The weights of two different units sum to at most one.
private lemma add_le_one {p : Y → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp : ∑ y, p y = 1) {y z : Y}
    (hyz : y ≠ z) : p y + p z ≤ 1 := by
  classical
  rw [← hp, ← sum_pair hyz]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hp0 x

omit [DecidableEq Y] in
-- The probability that a unit is drawn is nonnegative.
private lemma drawnProb_nonneg {p : Y → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp : ∑ y, p y = 1) (n : ℕ)
    (y : Y) : 0 ≤ drawnProb p n y := by
  have h1 := le_one hp0 hp y
  rw [drawnProb, sub_nonneg]
  exact pow_le_one₀ (by linarith) (by linarith [hp0 y])

omit [DecidableEq Y] in
-- A unit of positive weight is drawn with positive probability by at least one draw.
private lemma drawnProb_pos {p : Y → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp : ∑ y, p y = 1) {n : ℕ}
    (hn : 1 ≤ n) {y : Y} (hy : 0 < p y) : 0 < drawnProb p n y := by
  rw [drawnProb, sub_pos]
  exact pow_lt_one₀ (by linarith [le_one hp0 hp y]) (by linarith) (by omega)

/-! ### The covered part -/

/-- **For nonnegative weights and values, the covered part of a sequence of draws is at most the
target.** Let $Y$ be a finite set, $p, r : Y \to \mathbb{R}$ with $p(y) \ge 0$ and $r(y) \ge 0$ for
every $y$, and $\omega \in Y^n$ a sequence of draws, with $D(\omega)$ the set of the units that
appear in it. Then $\sum_{y \in D(\omega)} p(y) r(y) \le \sum_{y \in Y} p(y) r(y)$.

Source: derived here. -/
theorem coveredPart_le {p r : Y → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hr : ∀ y, 0 ≤ r y) {n : ℕ}
    (ω : Fin n → Y) : coveredPart p r ω ≤ ∑ y, p y * r y :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => mul_nonneg (hp0 y) (hr y)

/-- **For real weights $p$ of sum one on a finite set, the weighted mean over sequences of $n$ draws
of the sum of $p(y) r(y)$ over the distinct units drawn is $\sum_y p(y) r(y)$ minus $\sum_y p(y)
r(y) (1 - p(y))^n$.** Let $Y$ be a finite set, $p, r : Y \to \mathbb{R}$ with $\sum_y p(y) = 1$ and
$n$ a natural number, give each sequence of draws $\omega = (\omega_1, \dots, \omega_n) \in Y^n$ the
weight $\prod_i p(\omega_i)$, and let $C(\omega) = \sum_{y \in D(\omega)} p(y) r(y)$, with
$D(\omega)$ the set of the units that appear in $\omega$. Then $$\sum_y p(y) r(y) - \sum_{\omega}
\Bigl(\prod_i p(\omega_i)\Bigr) C(\omega) = \sum_y p(y) r(y) (1 - p(y))^n.$$ When $p$ is a
probability law the second sum is the mean of $C$ under $n$ independent draws.

Source: derived here. -/
theorem expectation_coveredPart {p : Y → ℝ} (hp : ∑ y, p y = 1) (r : Y → ℝ) (n : ℕ) :
    ∑ y, p y * r y - expectation (fun ω : Fin n → Y => ∏ i, p (ω i)) (coveredPart p r) =
      ∑ y, p y * r y * (1 - p y) ^ n := by
  have h : coveredPart p r = fun ω : Fin n → Y => ∑ y, p y * r y * ind y ω := by
    funext ω
    exact sum_image_eq _ ω
  rw [h, expectation_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [expectation_const_mul, expectation_ind hp, drawnProb]
  ring

/-! ### The reweighted estimate -/

-- The covariance of the indicators that two units are drawn.
private lemma covariance_ind {p : Y → ℝ} (hp : ∑ y, p y = 1) (n : ℕ) (y z : Y) :
    covariance (fun ω : Fin n → Y => ∏ i, p (ω i)) (ind y) (ind z) =
      if y = z then drawnProb p n y * (1 - drawnProb p n y)
      else (1 - p y - p z) ^ n - (1 - p y) ^ n * (1 - p z) ^ n := by
  have h1 : ∑ ω : Fin n → Y, ∏ i, p (ω i) = 1 := sum_pi_prod_eq_one hp
  rw [covariance_eq_sub h1, expectation_ind hp, expectation_ind hp]
  split_ifs with hyz
  · subst hyz
    have : (fun ω : Fin n → Y => ind y ω * ind y ω) = ind y := by
      funext ω
      simp only [ind]
      split_ifs <;> simp
    rw [this, expectation_ind hp]
    ring
  · rw [expectation_ind_mul hp n hyz, drawnProb, drawnProb]
    ring

-- The reweighted estimate as a sum of weighted indicators.
private lemma reweighted_eq (p r : Y → ℝ) (n : ℕ) :
    reweighted p r = fun ω : Fin n → Y => ∑ y, p y * r y / drawnProb p n y * ind y ω := by
  funext ω
  exact sum_image_eq _ ω

-- The variance of the reweighted estimate as a double sum of covariances.
private lemma variance_reweighted_eq {p : Y → ℝ} (r : Y → ℝ) (n : ℕ) :
    variance (fun ω : Fin n → Y => ∏ i, p (ω i)) (reweighted p r) =
      ∑ y, ∑ z, p y * r y / drawnProb p n y * (p z * r z / drawnProb p n z) *
        covariance (fun ω : Fin n → Y => ∏ i, p (ω i)) (ind y) (ind z) := by
  rw [← covariance_self, reweighted_eq, covariance_sum_mul_sum]

/-- **For $n \ge 1$ independent draws from a law on a finite set, the sum over the distinct units
drawn of $p(y) r(y)$ divided by the probability that $y$ is drawn is an unbiased estimate of $\sum_y
p(y) r(y)$.** Let $Y$ be a finite set, $p$ a probability law on $Y$ (so $p(y) \ge 0$ and $\sum_y
p(y) = 1$), $r : Y \to \mathbb{R}$ and $n$ a natural number. Let $Y_1, \dots, Y_n$ be independent
draws from $p$, $D$ the set of the distinct units drawn, $a(y) = 1 - (1 - p(y))^n$, and $H = \sum_{y
\in D} p(y) r(y) / a(y)$, where a fraction with denominator $0$ is read as $0$. If $n \ge 1$, then
$\mathbb{E}[H] = \sum_y p(y) r(y)$.

Source: derived here, except that, for laws that give every unit a positive probability, this is the
case of the present sampling design of the unbiasedness of the Horvitz–Thompson total (Horvitz and
Thompson (1952)): D. G. Horvitz and D. J. Thompson, *A generalization of sampling without
replacement from a finite universe*, Journal of the American Statistical Association 47(260)
(1952), 663-685 (not read; unverified). -/
theorem expectation_reweighted {p : Y → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp : ∑ y, p y = 1)
    (r : Y → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    expectation (fun ω : Fin n → Y => ∏ i, p (ω i)) (reweighted p r) = ∑ y, p y * r y := by
  rw [reweighted_eq, expectation_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [expectation_const_mul, expectation_ind hp]
  rcases (hp0 y).lt_or_eq with hy | hy
  · exact div_mul_cancel₀ _ (drawnProb_pos hp0 hp hn hy).ne'
  · rw [← hy]
    simp

/-- **For independent draws from a law on a finite set and nonnegative values, the variance of the
sum over the distinct units drawn of $p(y) r(y)$ divided by the probability that $y$ is drawn is at
most $\sum_y p(y)^2 r(y)^2 (1 - p(y))^n / (1 - (1 - p(y))^n)$.** Let $Y$ be a finite set, $p$ a
probability law on $Y$ (so $p(y) \ge 0$ and $\sum_y p(y) = 1$), $r : Y \to \mathbb{R}$ and $n$ a
natural number. Let $Y_1, \dots, Y_n$ be independent draws from $p$, $D$ the set of the distinct
units drawn, $a(y) = 1 - (1 - p(y))^n$, and $H = \sum_{y \in D} p(y) r(y) / a(y)$, where here and
below a fraction with denominator $0$ is read as $0$. If $r(y) \ge 0$ for every $y$, then
$$\mathrm{Var}(H) \le \sum_y \frac{p(y)^2 r(y)^2 (1 - p(y))^n}{1 - (1 - p(y))^n}.$$

Source: derived here. -/
theorem variance_reweighted_le {p r : Y → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp : ∑ y, p y = 1)
    (hr : ∀ y, 0 ≤ r y) (n : ℕ) :
    variance (fun ω : Fin n → Y => ∏ i, p (ω i)) (reweighted p r) ≤
      ∑ y, p y ^ 2 * r y ^ 2 * (1 - p y) ^ n / (1 - (1 - p y) ^ n) := by
  rw [variance_reweighted_eq]
  refine sum_le_sum fun y _ => ?_
  have hc0 : ∀ x, 0 ≤ p x * r x / drawnProb p n x := fun x =>
    div_nonneg (mul_nonneg (hp0 x) (hr x)) (drawnProb_nonneg hp0 hp n x)
  rw [← add_sum_erase _ _ (mem_univ y)]
  have hoff : ∑ z ∈ univ.erase y, p y * r y / drawnProb p n y * (p z * r z / drawnProb p n z) *
      covariance (fun ω : Fin n → Y => ∏ i, p (ω i)) (ind y) (ind z) ≤ 0 := by
    refine sum_nonpos fun z hz => ?_
    have hzy : y ≠ z := (ne_of_mem_erase hz).symm
    rw [covariance_ind hp]
    simp only [hzy, ite_false]
    apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hc0 y) (hc0 z))
    have h0 : 0 ≤ 1 - p y - p z := by linarith [add_le_one hp0 hp hzy]
    have hle : 1 - p y - p z ≤ (1 - p y) * (1 - p z) := by nlinarith [hp0 y, hp0 z]
    rw [← mul_pow]
    linarith [pow_le_pow_left₀ h0 hle n]
  have hdiag : p y * r y / drawnProb p n y * (p y * r y / drawnProb p n y) *
      covariance (fun ω : Fin n → Y => ∏ i, p (ω i)) (ind y) (ind y) =
        p y ^ 2 * r y ^ 2 * (1 - p y) ^ n / (1 - (1 - p y) ^ n) := by
    rw [covariance_ind hp]
    simp only [ite_true, drawnProb]
    rcases eq_or_ne (1 - (1 - p y) ^ n) 0 with h | h
    · rw [h]
      simp
    · field_simp
      ring
  linarith

/-! ### The mean of the draws -/

omit [DecidableEq Y] in
/-- **For real weights of sum one, the variance of the mean of $n$ draws is the variance of one draw
divided by $n$.** Let $Y$ be a finite set, $p : Y \to \mathbb{R}$ with $\sum_y p(y) = 1$, $r : Y \to
\mathbb{R}$ and $n$ a natural number; give each sequence $\omega \in Y^n$ the weight $\prod_i
p(\omega_i)$, and let $M(\omega) = \frac1n \sum_i r(\omega_i)$. Then the weighted variance of $M$ is
$\mathrm{Var}_p(r)/n$, where $\mathrm{Var}_p(r) = \sum_y p(y)(r(y) - \sum_z p(z) r(z))^2$; for $n =
0$ both sides are $0$.

Source: for a probability law, the classical variance of the mean of $n$ independent draws: this
mean is the estimator of M. H. Hansen and W. N. Hurwitz, *On the theory of sampling from finite
populations*, Annals of Mathematical Statistics 14, 1943 (not read; unverified), for the values
$p(y) r(y)$ drawn with the probabilities $p(y)$, and its variance is given there. Derived here: the
statement for real weights of sum one, with its proof. -/
theorem variance_sampleMean_draws {p : Y → ℝ} (hp : ∑ y, p y = 1) (r : Y → ℝ) (n : ℕ) :
    variance (fun ω : Fin n → Y => ∏ i, p (ω i)) (fun ω => sampleMean fun k => r (ω k)) =
      variance p r / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [variance, expectation, sampleMean_eq_sum_div]
  have h1 : ∑ ω : Fin n → Y, ∏ i, p (ω i) = 1 := sum_pi_prod_eq_one hp
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hM : (fun ω : Fin n → Y => sampleMean fun k => r (ω k)) =
      fun ω => ∑ i : Fin n, (1 / (n : ℝ)) * (fun (i : Fin n) (ω : Fin n → Y) => r (ω i)) i ω := by
    funext ω
    change _ = ∑ i, 1 / (n : ℝ) * r (ω i)
    rw [sampleMean_eq_sum_div, Fintype.card_fin, ← mul_sum]
    ring
  rw [← covariance_self, hM, covariance_sum_mul_sum]
  have hcov : ∀ i j : Fin n, covariance (fun ω : Fin n → Y => ∏ k, p (ω k))
      (fun ω => r (ω i)) (fun ω => r (ω j)) = if i = j then variance p r else 0 := by
    intro i j
    rw [covariance_eq_sub h1]
    split_ifs with hij
    · subst hij
      have e1 := expectation_pi_eval hp i (fun a => r a * r a)
      have e2 := expectation_pi_eval hp i r
      rw [e1, e2, variance_eq_sub hp]
      simp only [sq]
    · rw [expectation_pi_eval_mul_eval hp hij, expectation_pi_eval hp, expectation_pi_eval hp]
      ring
  simp only [hcov, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-! ### One right answer -/

-- The comparison of the two variances for one right answer of probability `q`.
private lemma one_answer_ineq {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    q ^ 2 * (1 - q) ^ n / (1 - (1 - q) ^ n) ≤ q * (1 - q) / n ∧
      (q ^ 2 * (1 - q) ^ n / (1 - (1 - q) ^ n) = q * (1 - q) / n ↔
        n = 1 ∨ q = 0 ∨ q = 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases h0.lt_or_eq with hq0 | hq0
  swap
  · subst hq0
    simp
  rcases h1.lt_or_eq with hq1 | hq1
  swap
  · subst hq1
    simp
  set u := 1 - q with hu
  have hu0 : 0 < u := by linarith
  have hu1 : u < 1 := by linarith
  set S := ∑ k ∈ range (m + 1), u ^ k with hS
  have hgeom : 1 - u ^ (m + 1) = q * S := by
    have := geom_sum_mul u (m + 1)
    rw [← hS] at this
    have hq : q = 1 - u := by linarith
    rw [hq]
    linarith
  -- Every term of the geometric sum is at least the last one.
  have hSge : ((m : ℝ) + 1) * u ^ m ≤ S := by
    have : ∀ k ∈ range (m + 1), u ^ m ≤ u ^ k := fun k hk =>
      pow_le_pow_of_le_one hu0.le hu1.le (Nat.lt_succ_iff.1 (mem_range.1 hk))
    have h := sum_le_sum this
    rw [sum_const, card_range, nsmul_eq_mul] at h
    push_cast at h
    linarith
  have hSgt : 1 ≤ m → ((m : ℝ) + 1) * u ^ m < S := by
    intro hm
    have hle : ∀ k ∈ range (m + 1), u ^ m ≤ u ^ k := fun k hk =>
      pow_le_pow_of_le_one hu0.le hu1.le (Nat.lt_succ_iff.1 (mem_range.1 hk))
    have hlt : u ^ m < u ^ 0 := by
      rw [pow_zero]
      exact pow_lt_one₀ hu0.le hu1 (by omega)
    have h := sum_lt_sum hle ⟨0, mem_range.2 (by omega), hlt⟩
    rw [sum_const, card_range, nsmul_eq_mul] at h
    push_cast at h
    linarith
  have hSpos : 0 < S := lt_of_lt_of_le (by positivity) hSge
  have hD : 0 < 1 - u ^ (m + 1) := by rw [hgeom]; positivity
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast, hgeom]
  have hL : q ^ 2 * u ^ (m + 1) / (q * S) = q * u * u ^ m / S := by
    field_simp
    ring
  rw [hL]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hSpos hm1]
    have : 0 < q * u := by positivity
    nlinarith
  · constructor
    · intro heq
      left
      by_contra hm
      have hm' : 1 ≤ m := by omega
      have := hSgt hm'
      rw [div_eq_div_iff hSpos.ne' hm1.ne'] at heq
      have hqu : 0 < q * u := by positivity
      nlinarith
    · rintro (h | h | h)
      · have hm : m = 0 := by omega
        subst hm
        simp [hS]
      · linarith
      · linarith

/-- **For $n \ge 1$ independent draws from a law on a finite set and a single right answer, the
estimate from the distinct answers does not have a larger variance than the share of right answers
among the draws, and has the same only for one draw or a right answer of probability $0$ or $1$.**
Let $Y$ be a finite set, $p$ a probability law on $Y$ (so $p(y) \ge 0$ and $\sum_y p(y) = 1$), $r :
Y \to \mathbb{R}$ and $n$ a natural number. Let $Y_1, \dots, Y_n$ be independent draws from $p$, $D$
the set of the distinct units drawn, $a(y) = 1 - (1 - p(y))^n$, and $H = \sum_{y \in D} p(y) r(y) /
a(y)$, where here and below a fraction with denominator $0$ is read as $0$. Let $y_0 \in Y$, $q =
p(y_0)$, let $r$ be $1$ at $y_0$ and $0$ elsewhere, let $n \ge 1$, and let $M = \frac1n \sum_i
r(Y_i)$. Then:

1. $\mathrm{Var}(H) = q^2 (1 - q)^n / (1 - (1 - q)^n)$;
2. $\mathrm{Var}(M) = q (1 - q) / n$;
3. $\mathrm{Var}(H) \le \mathrm{Var}(M)$;
4. $\mathrm{Var}(H) = \mathrm{Var}(M)$ if and only if $n = 1$, $q = 0$ or $q = 1$.

Source: derived here. -/
theorem one_right_answer {p : Y → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp : ∑ y, p y = 1) (y₀ : Y)
    (r : Y → ℝ) (hr : ∀ y, r y = if y = y₀ then 1 else 0) {n : ℕ} (hn : 1 ≤ n) :
    variance (fun ω : Fin n → Y => ∏ i, p (ω i)) (reweighted p r) =
      p y₀ ^ 2 * (1 - p y₀) ^ n / (1 - (1 - p y₀) ^ n) ∧
    variance (fun ω : Fin n → Y => ∏ i, p (ω i)) (fun ω => sampleMean fun k => r (ω k)) =
      p y₀ * (1 - p y₀) / n ∧
    variance (fun ω : Fin n → Y => ∏ i, p (ω i)) (reweighted p r) ≤
      variance (fun ω : Fin n → Y => ∏ i, p (ω i)) (fun ω => sampleMean fun k => r (ω k)) ∧
    (variance (fun ω : Fin n → Y => ∏ i, p (ω i)) (reweighted p r) =
        variance (fun ω : Fin n → Y => ∏ i, p (ω i)) (fun ω => sampleMean fun k => r (ω k)) ↔
      n = 1 ∨ p y₀ = 0 ∨ p y₀ = 1) := by
  have hH : variance (fun ω : Fin n → Y => ∏ i, p (ω i)) (reweighted p r) =
      p y₀ ^ 2 * (1 - p y₀) ^ n / (1 - (1 - p y₀) ^ n) := by
    rw [variance_reweighted_eq]
    have hc : ∀ y, y ≠ y₀ → p y * r y / drawnProb p n y = 0 := fun y hy => by
      rw [hr y]
      simp [hy]
    rw [sum_eq_single y₀ (fun y _ hy => by
        refine sum_eq_zero fun z _ => ?_
        rw [hc y hy, zero_mul, zero_mul]) (by simp)]
    rw [sum_eq_single y₀ (fun z _ hz => by rw [hc z hz, mul_zero, zero_mul]) (by simp)]
    rw [covariance_ind hp, hr y₀]
    simp only [ite_true, mul_one, drawnProb]
    rcases eq_or_ne (1 - (1 - p y₀) ^ n) 0 with h | h
    · rw [h]
      simp
    · field_simp
      ring
  have hM : variance (fun ω : Fin n → Y => ∏ i, p (ω i)) (fun ω => sampleMean fun k => r (ω k)) =
      p y₀ * (1 - p y₀) / n := by
    rw [variance_sampleMean_draws hp r n, variance_eq_sub hp]
    have hE : expectation p r = p y₀ := by
      simp only [expectation, hr, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    have hE2 : expectation p (fun x => r x ^ 2) = p y₀ := by
      simp only [expectation, hr]
      simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [hE, hE2]
    ring
  obtain ⟨hle, hiff⟩ := one_answer_ineq (hp0 y₀) (le_one hp0 hp y₀) hn
  rw [hH, hM]
  exact ⟨rfl, rfl, hle, hiff⟩

/-! ### When every answer is right -/

/-- **When every answer is right, the share of right answers among the draws has no error, but the
estimate from the distinct answers has a positive variance, for at least two draws and two answers
of positive probability.** Let $Y$ be a finite set, $p$ a probability law on $Y$ (so $p(y) \ge 0$
and $\sum_y p(y) = 1$) and $n$ a natural number. Let $Y_1, \dots, Y_n$ be independent draws from
$p$, $D$ the set of the distinct units drawn, $a(y) = 1 - (1 - p(y))^n$, and
$H = \sum_{y \in D} p(y) / a(y)$, where a fraction with denominator $0$ is read as $0$. Assume
$n \ge 2$ and that two different units $y$ and $z$ have $p(y) > 0$ and $p(z) > 0$. Then:

1. for the values $r = 1$, the mean $\frac1n \sum_i r(Y_i)$ equals $1 = \sum_y p(y) r(y)$ for every
   sequence of draws;
2. $\mathrm{Var}(H) > 0$.

Source: derived here. -/
theorem all_right {p : Y → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp : ∑ y, p y = 1) {n : ℕ} (hn : 2 ≤ n)
    {y z : Y} (hyz : y ≠ z) (hy : 0 < p y) (hz : 0 < p z) :
    (∀ ω : Fin n → Y, (sampleMean fun k => (fun _ : Y => (1 : ℝ)) (ω k)) = 1) ∧
    0 < variance (fun ω : Fin n → Y => ∏ i, p (ω i)) (reweighted p fun _ => 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨fun ω => ?_, ?_⟩
  · rw [sampleMean_eq_sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self hn0
  · have hE : expectation (fun ω : Fin n → Y => ∏ i, p (ω i)) (reweighted p fun _ => 1) = 1 := by
      rw [expectation_reweighted hp0 hp _ (by omega)]
      simp [hp]
    set ω₀ : Fin n → Y := fun _ => y with hω₀
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    have hval : reweighted p (fun _ => 1) ω₀ = p y / drawnProb p n y := by
      rw [reweighted, hω₀, image_const hne, sum_singleton, mul_one]
    have hpy1 : p y < 1 := by linarith [add_le_one hp0 hp hyz]
    have hlt : p y < drawnProb p n y := by
      rw [drawnProb]
      have := pow_lt_self_of_lt_one₀ (a := 1 - p y) (by linarith) (by linarith)
        (show 1 < n by omega)
      linarith
    have hval1 : reweighted p (fun _ => 1) ω₀ < 1 := by
      rw [hval, div_lt_one (by linarith)]
      exact hlt
    have hterm : 0 < (∏ i, p (ω₀ i)) * (reweighted p (fun _ => 1) ω₀ - 1) ^ 2 := by
      apply mul_pos
      · rw [hω₀]
        simp only [prod_const, card_univ, Fintype.card_fin]
        exact pow_pos hy n
      · have : reweighted p (fun _ => 1) ω₀ - 1 ≠ 0 := by linarith
        positivity
    rw [variance, hE]
    refine lt_of_lt_of_le hterm ?_
    exact single_le_sum (f := fun ω : Fin n → Y => (∏ i, p (ω i)) *
      (reweighted p (fun _ => 1) ω - 1) ^ 2)
      (fun ω _ => mul_nonneg (prod_nonneg fun i _ => hp0 _) (sq_nonneg _)) (mem_univ ω₀)

end MathlibExt.Probability.Sampling.DistinctDraws
