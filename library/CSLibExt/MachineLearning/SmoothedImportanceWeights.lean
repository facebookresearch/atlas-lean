/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability

/-!
# Choosing a policy from old data with smoothed weights

Answers and their rewards were recorded with an old policy $\mu$, and the best of $N$ new policies
is to be chosen from these data. Weighting each reward by $w(y) = \pi(y)/\mu(y)$ is right on
average, but one rare answer with a huge weight can decide the choice. The smoothed estimate
replaces the weight $w$ by $w/(1 + \gamma w)$:
$$\hat V_\gamma(\pi) = \frac1n \sum_{i=1}^n \frac{w(y_i)\, r(y_i)}{1 + \gamma w(y_i)}.$$
Here the answers $y_1, \dots, y_n$ are drawn independently from a logging policy $\mu$ that charges
every answer, the rewards $r(y) \in [0, 1]$ are functions of the answer, the policies satisfy
$\pi \ge 0$, $V(\pi) = \sum_y \pi(y) r(y)$ is the value and $M(\pi) = \sum_y \pi(y)^2/\mu(y)$ the
coverage of $\pi$ by the data; when $\pi$ sums to $1$, $M(\pi) = 1 + \chi^2(\pi \| \mu)$.

* `smoothedEstimate`: the smoothed estimate.
* `smoothedEstimate_mean`: for $\gamma \ge 0$ and $n \ge 1$,
  $V(\pi) - \gamma M(\pi) \le \mathbb{E}\, \hat V_\gamma(\pi) \le V(\pi)$.
* `smoothedEstimate_rarely_above`: for $\gamma > 0$ and $\delta > 0$, the smoothed estimate exceeds
  the value by $\log(1/\delta)/(2\gamma n)$ or more with probability at most $\delta$, whatever the
  largest weight.
* `smoothedEstimate_choice`: choosing the largest of $N$ smoothed estimates loses, against each
  candidate $j$, at most $\gamma M_j + \sqrt{2 M_j \log(1/\delta)/n} + \log(N/\delta)/(2\gamma n)$,
  with probability at least $1 - 2\delta$, where $M_j = M(\pi_j)$; the bound depends on the coverage
  of candidate $j$ only.
* `unsmoothedEstimate_wrong_order`: in an example with $n \ge 2$, a logging policy that depends on
  $n$, two answers and two policies whose values differ by $1/2$, the unsmoothed estimates rank the
  two policies in the wrong order with probability exactly $1 - (2 - 1/n)(1 - 1/n)^{n - 1} \ge 1/4$.

**Reading.** The estimates with smoothing are seldom much too high whatever the weights, so what
one pays depends on how well the data cover the policy one compares with, not on the worst
candidate. The smoothing costs a bias of at most $\gamma M(\pi)$, a bound known in advance. For one
candidate $j$ with $M_j > 0$ and for $0 < \delta < N$, the choice
$\gamma = \sqrt{\log(N/\delta)/(2 n M_j)}$ gives the least sum of the two terms that depend on
$\gamma$, $2\sqrt{M_j \log(N/\delta)/(2n)}$ (not formalized); candidates of different coverages
would need different $\gamma$. Nothing is claimed for an unknown logging policy, for dependent
data, for infinitely many policies or about optimality.

## Implementation notes

For $u \ge 0$, $2u/(1 + u) \le \log(1 + 2u)$, so the exponential of $2\gamma$ times the smoothed
term of one draw has mean at most $1 + 2\gamma V(\pi) \le e^{2\gamma V(\pi)}$; the bound on the
probability of a too high estimate follows from the independence of the draws and Markov's
inequality. For the comparator, $e^{-x} \le 1 - x + x^2/2$ for $x \ge 0$ bounds the lower tail of a
mean of nonnegative draws with second moment at most $M$. In the example, the wrong order happens
exactly when the second answer is drawn at least twice.

A quotient by $0$ is $0$ and the square root of a negative number is $0$. For $\gamma \ge 0$ and
$\pi \ge 0$ the denominators $1 + \gamma w$ are at least $1$; the first convention matters only for
the identity of `smoothedEstimate_mean`, which holds for all real $\gamma$ and $\pi$. The second
one matters only for $\delta > 1$ in `smoothedEstimate_choice`, whose conclusion is empty for
$\delta \ge 1/2$.

## References

* G. Neu, *Explore no more: Improved high-probability regret bounds for non-stochastic bandits*,
  NeurIPS 2015 (not read; unverified).
* G. Gabbianelli, G. Neu and M. Papini, *Importance-Weighted Offline Learning Done Right*, ALT 2024
  (not read; unverified).
-/

@[expose] public section

open Finset
open MathlibExt.Probability.FiniteProbability

namespace Cslib.MachineLearning

variable {Y : Type*} [Fintype Y]

/-- **Smoothed importance-weighted estimate.** Let $Y$ be a finite set of answers, $\mu$ and $\pi$
real functions on $Y$ (a logging policy and a policy), $r : Y \to \mathbb{R}$ the rewards and
$\gamma \in \mathbb{R}$. For answers $y_1, \dots, y_n$, with the weight $w(y) = \pi(y)/\mu(y)$, the
smoothed estimate of the value of $\pi$ is
$$\hat V_\gamma(\pi) = \frac1n \sum_{i=1}^n \frac{w(y_i)\, r(y_i)}{1 + \gamma w(y_i)},$$
with $\hat V_\gamma(\pi) = 0$ for $n = 0$; for $\gamma = 0$ it is the plain importance-weighted
estimate. A quotient by $0$ is $0$.

Source: introduced here. Background: G. Neu, *Explore no more: Improved high-probability regret
bounds for non-stochastic bandits*, NeurIPS 2015 (not read; unverified); G. Gabbianelli, G. Neu and
M. Papini, *Importance-Weighted Offline Learning Done Right*, ALT 2024 (not read; unverified). -/
noncomputable def smoothedEstimate {n : ℕ} (γ : ℝ) (μ π r : Y → ℝ) (ys : Fin n → Y) : ℝ :=
  sampleMean fun d ↦ π (ys d) / μ (ys d) * r (ys d) / (1 + γ * (π (ys d) / μ (ys d)))

/-! ### Elementary inequalities -/

-- `2u/(1 + u) ≤ log (1 + 2u)` for `u ≥ 0`.
private theorem two_mul_div_le_log {u : ℝ} (hu : 0 ≤ u) :
    2 * u / (1 + u) ≤ Real.log (1 + 2 * u) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + 2 * x) - 2 * x / (1 + x)
  have hD (x : ℝ) (hx : x ∈ Set.Ici (0 : ℝ)) :
      HasDerivAt f (2 * x ^ 2 / ((1 + 2 * x) * (1 + x) ^ 2)) x := by
    have hx0 : 0 ≤ x := hx
    have h1 : 0 < 1 + 2 * x := by linarith
    have h2 : 0 < 1 + x := by linarith
    have hlog := (((hasDerivAt_id x).const_mul 2).const_add 1).log h1.ne'
    have hq := ((hasDerivAt_id x).const_mul 2).div ((hasDerivAt_id x).const_add 1) h2.ne'
    convert hlog.sub hq using 1
    · funext y
      simp only [f, id_eq, Pi.sub_apply, Pi.div_apply]
    · simp only [id_eq, mul_one]
      field_simp
      ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx ↦ (hD x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hD x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ by
        have hx0 : (0 : ℝ) ≤ x := interior_subset hx
        positivity)
  have h := hmono (by norm_num : (0 : ℝ) ∈ Set.Ici 0) hu hu
  simp only [f, mul_zero, add_zero, Real.log_one, zero_div, sub_zero] at h
  linarith

-- `e^{-x} ≤ 1 - x + x^2/2` for `x ≥ 0`.
private theorem exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hD (t : ℝ) : HasDerivAt f (-1 + t + Real.exp (-t)) t := by
    have e4 := (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
    have hpoly := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
      ((hasDerivAt_pow 2 t).div_const 2)
    convert hpoly.sub e4 using 1
    · funext y
      simp only [f, id_eq, Function.comp_apply, Pi.sub_apply, Pi.add_apply]
    · simp only [Nat.cast_ofNat]
      ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ (hD t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hD t).hasDerivWithinAt)
      (fun t ht ↦ by
        have := Real.add_one_le_exp (-t)
        have ht0 : (0 : ℝ) ≤ t := interior_subset ht
        linarith)
  have h := hmono (by norm_num : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simp only [f, neg_zero, Real.exp_zero] at h
  norm_num at h
  linarith

/-! ### Sums over the data -/

-- Markov's inequality: an event on which `F ≥ c > 0` has probability at most `E[F] / c`.
private theorem prob_le_expectation_div {α : Type*} [Fintype α] {p F : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hF : ∀ x, 0 ≤ F x) (s : Finset α) {c : ℝ} (hc : 0 < c)
    (hs : ∀ x ∈ s, c ≤ F x) : prob p s ≤ expectation p F / c := by
  rw [prob, expectation, le_div_iff₀ hc, sum_mul]
  calc ∑ x ∈ s, p x * c ≤ ∑ x ∈ s, p x * F x :=
        sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hs x hx) (hp x)
    _ ≤ ∑ x, p x * F x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ s) fun x _ _ ↦ mul_nonneg (hp x) (hF x)

-- The expectation of the exponential of a sum over the draws is the `n`-th power of the
-- expectation for one draw.
private theorem expectation_exp_sum {n : ℕ} (μ f : Y → ℝ) :
    expectation (fun ys : Fin n → Y ↦ ∏ d, μ (ys d)) (fun ys ↦ Real.exp (∑ d, f (ys d))) =
      (expectation μ fun y ↦ Real.exp (f y)) ^ n := by
  have h := expectation_pi_prod μ fun (_ : Fin n) y ↦ Real.exp (f y)
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  rw [← h]
  congr 1
  funext ys
  rw [Real.exp_sum]

-- The sample mean times the number of draws is the sum.
private theorem card_mul_sampleMean_fin {n : ℕ} (x : Fin n → ℝ) :
    (n : ℝ) * sampleMean x = ∑ d, x d := by
  have := card_mul_sampleMean x
  simpa using this

-- The expectation of the estimate is the mean of one smoothed term.
private theorem expectation_smoothedEstimate {n : ℕ} (hn : n ≠ 0) (γ : ℝ) {μ : Y → ℝ}
    (hμ1 : ∑ y, μ y = 1) (π r : Y → ℝ) :
    expectation (fun ys : Fin n → Y ↦ ∏ d, μ (ys d)) (smoothedEstimate γ μ π r) =
      expectation μ fun y ↦ π y / μ y * r y / (1 + γ * (π y / μ y)) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  exact expectation_sampleMean hμ1 fun y ↦ π y / μ y * r y / (1 + γ * (π y / μ y))

-- A smoothed term is nonnegative and at most the weight.
private theorem smoothed_term_bounds {γ a m ρ : ℝ} (hγ : 0 ≤ γ) (hm : 0 < m) (ha : 0 ≤ a)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    0 ≤ a / m * ρ / (1 + γ * (a / m)) ∧ a / m * ρ / (1 + γ * (a / m)) ≤ a / m := by
  have hw : 0 ≤ a / m := div_nonneg ha hm.le
  have hD : 1 ≤ 1 + γ * (a / m) := by nlinarith
  refine ⟨div_nonneg (mul_nonneg hw hρ.1) (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

-- The lower tail of the mean of nonnegative draws with second moment at most `s`.
private theorem prob_sampleMean_lt {n : ℕ} (hn : n ≠ 0) {μ : Y → ℝ} (hμ0 : ∀ y, 0 ≤ μ y)
    (hμ1 : ∑ y, μ y = 1) {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y) {s : ℝ} (hs : 0 < s)
    (hgs : ∑ y, μ y * g y ^ 2 ≤ s) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    prob (fun ys : Fin n → Y ↦ ∏ d, μ (ys d)) (univ.filter fun ys ↦
      sampleMean (fun d ↦ g (ys d)) < expectation μ g - √(2 * s * Real.log (1 / δ) / n)) ≤ δ := by
  set L := Real.log (1 / δ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set ε := √(2 * s * L / n) with hε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hε2 : ε ^ 2 = 2 * s * L / n := Real.sq_sqrt (by positivity)
  set lam := ε / s with hlam
  have hlam0 : 0 ≤ lam := div_nonneg hε0 hs.le
  set E := expectation μ g with hE
  -- one draw: `E e^{-λ g} ≤ exp(-λ E g + λ² s / 2)`
  have hone : expectation μ (fun y ↦ Real.exp (-(lam * g y))) ≤
      Real.exp (-(lam * E) + lam ^ 2 * s / 2) := by
    calc expectation μ (fun y ↦ Real.exp (-(lam * g y)))
        ≤ ∑ y, μ y * (1 - lam * g y + (lam * g y) ^ 2 / 2) :=
          sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
            (exp_neg_le_quadratic (mul_nonneg hlam0 (hg y))) (hμ0 y)
      _ = 1 - lam * E + lam ^ 2 * (∑ y, μ y * g y ^ 2) / 2 := by
          simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_one, hμ1, hE,
            expectation, mul_sum, sum_div]
          refine congrArg₂ _ (congrArg₂ _ rfl (sum_congr rfl fun y _ ↦ by ring))
            (sum_congr rfl fun y _ ↦ by ring)
      _ ≤ 1 + (-(lam * E) + lam ^ 2 * s / 2) := by
          have := mul_le_mul_of_nonneg_left hgs (sq_nonneg lam)
          linarith
      _ ≤ Real.exp (-(lam * E) + lam ^ 2 * s / 2) := by
          linarith [Real.add_one_le_exp (-(lam * E) + lam ^ 2 * s / 2)]
  have hnn : 0 ≤ expectation μ (fun y ↦ Real.exp (-(lam * g y))) :=
    sum_nonneg fun y _ ↦ mul_nonneg (hμ0 y) (Real.exp_pos _).le
  -- all the draws
  have hall : expectation (fun ys : Fin n → Y ↦ ∏ d, μ (ys d))
      (fun ys ↦ Real.exp (∑ d, -(lam * g (ys d)))) ≤
      Real.exp (n * (-(lam * E) + lam ^ 2 * s / 2)) := by
    rw [expectation_exp_sum μ fun y ↦ -(lam * g y)]
    calc (expectation μ fun y ↦ Real.exp (-(lam * g y))) ^ n
        ≤ Real.exp (-(lam * E) + lam ^ 2 * s / 2) ^ n := pow_le_pow_left₀ hnn hone n
      _ = Real.exp (n * (-(lam * E) + lam ^ 2 * s / 2)) := by rw [← Real.exp_nat_mul]
  have hP : ∀ ys : Fin n → Y, 0 ≤ ∏ d, μ (ys d) := fun ys ↦ prod_nonneg fun d _ ↦ hμ0 _
  refine (prob_le_expectation_div (F := fun ys ↦ Real.exp (∑ d, -(lam * g (ys d)))) hP
    (fun ys ↦ (Real.exp_pos _).le) _ (Real.exp_pos (-(lam * n * (E - ε)))) fun ys hys ↦ ?_).trans ?_
  · rw [mem_filter] at hys
    have hsum := card_mul_sampleMean_fin fun d ↦ g (ys d)
    refine Real.exp_le_exp.2 ?_
    rw [sum_neg_distrib, ← mul_sum, ← hsum]
    have := mul_le_mul_of_nonneg_left hys.2.le (mul_nonneg hlam0 hn0.le)
    nlinarith
  · rw [div_le_iff₀ (Real.exp_pos _)]
    refine hall.trans (le_of_eq ?_)
    rw [← Real.exp_log hδ, ← Real.exp_add]
    congr 1
    have hLs : L = n * ε ^ 2 / (2 * s) := by
      rw [hε2]
      field_simp
    rw [hlam, show Real.log δ = -L by rw [hL, one_div, Real.log_inv, neg_neg]]
    rw [hLs]
    field_simp
    ring

-- The probability of an event and of its complement sum to `1` under the law of the data.
private theorem prob_filter_add_not {n : ℕ} {μ : Y → ℝ} (hμ1 : ∑ y, μ y = 1)
    (P : (Fin n → Y) → Prop) [DecidablePred P] :
    prob (fun ys : Fin n → Y ↦ ∏ d, μ (ys d)) (univ.filter P) +
      prob (fun ys : Fin n → Y ↦ ∏ d, μ (ys d)) (univ.filter fun ys ↦ ¬ P ys) = 1 := by
  classical
  have h := prob_add_prob_compl (sum_pi_prod_eq_one (ι := Fin n) hμ1) (univ.filter P)
  rwa [compl_filter] at h

-- Three terms of the binomial expansion: `(1 + x)^m` is at least
-- `1 + m x + m(m - 1)/2 x^2 + m(m - 1)(m - 2)/6 x^3` for `x ≥ 0`.
private theorem cubic_le_one_add_pow {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    1 + m * x + m * (m - 1) / 2 * x ^ 2 + m * (m - 1) * (m - 2) / 6 * x ^ 3 ≤ (1 + x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hb : 0 ≤ (m : ℝ) * (m - 1) * (m - 2) := by
      rcases m with _ | _ | _ | k
      · simp
      · simp
      · norm_num
      · push_cast
        nlinarith [sq_nonneg (k : ℝ), (k.cast_nonneg : (0 : ℝ) ≤ k)]
    rw [pow_succ (1 + x) m]
    have h1 : 0 ≤ 1 + x := by linarith
    have h2 := mul_le_mul_of_nonneg_right ih h1
    have h3 : (1 + m * x + m * (m - 1) / 2 * x ^ 2 + m * (m - 1) * (m - 2) / 6 * x ^ 3) * (1 + x) -
        (1 + ((m + 1 : ℕ) : ℝ) * x + ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2 * x ^ 2 +
          ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * (((m + 1 : ℕ) : ℝ) - 2) / 6 * x ^ 3) =
        (m : ℝ) * (m - 1) * (m - 2) / 6 * x ^ 4 := by
      push_cast
      ring
    have h4 : 0 ≤ (m : ℝ) * (m - 1) * (m - 2) / 6 * x ^ 4 := by positivity
    linarith

-- The two answers of the example are ranked wrongly at least with probability `1/4`.
private theorem quarter_le {n : ℕ} (hn : 2 ≤ n) :
    1 / 4 ≤ 1 - (2 - 1 / (n : ℝ)) * (1 - 1 / n) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := by linarith
  simp only [Nat.add_sub_cancel]
  push_cast
  have hT := cubic_le_one_add_pow (x := 1 / (m : ℝ)) (by positivity) m
  have hprod : ((1 : ℝ) - 1 / (m + 1)) ^ m * (1 + 1 / m) ^ m = 1 := by
    rw [← mul_pow]
    have : ((1 : ℝ) - 1 / (m + 1)) * (1 + 1 / m) = 1 := by
      field_simp
      ring
    rw [this, one_pow]
  have hkey : 4 * (2 - 1 / ((m : ℝ) + 1)) ≤ 3 * (1 + m * (1 / m) + m * (m - 1) / 2 * (1 / m) ^ 2 +
      m * (m - 1) * (m - 2) / 6 * (1 / m) ^ 3) := by
    have hdiff : 3 * (1 + m * (1 / m) + m * (m - 1) / 2 * (1 / m) ^ 2 +
        m * (m - 1) * (m - 2) / 6 * (1 / (m : ℝ)) ^ 3) - 4 * (2 - 1 / ((m : ℝ) + 1)) =
        (m - 1) ^ 2 / (m ^ 2 * (m + 1)) := by
      field_simp
      ring
    have : 0 ≤ ((m : ℝ) - 1) ^ 2 / (m ^ 2 * (m + 1)) := by positivity
    linarith
  have hpos : 0 < ((1 : ℝ) + 1 / m) ^ m := by positivity
  have hA : (0 : ℝ) ≤ 2 - 1 / (m + 1) := by
    rw [sub_nonneg, div_le_iff₀ (by linarith)]
    linarith
  have hB : ((1 : ℝ) - 1 / (m + 1)) ^ m = 1 / (1 + 1 / m) ^ m := by
    rw [eq_div_iff hpos.ne', hprod]
  rw [hB]
  rw [show (2 - 1 / ((m : ℝ) + 1)) * (1 / (1 + 1 / m) ^ m) =
    (2 - 1 / ((m : ℝ) + 1)) / (1 + 1 / m) ^ m by ring]
  have : (2 - 1 / ((m : ℝ) + 1)) / (1 + 1 / m) ^ m ≤ 3 / 4 := by
    rw [div_le_iff₀ hpos]
    linarith
  linarith

/-! ### The theorems -/

/-- **For answers drawn from a logging policy that charges every answer, the smoothed estimate of a
policy has mean $\sum_y \pi(y) r(y)/(1 + \gamma \pi(y)/\mu(y))$, and, for a policy $\pi \ge 0$,
rewards in $[0, 1]$ and $\gamma \ge 0$, this mean lies between $V(\pi) - \gamma M(\pi)$ and
$V(\pi)$.** Let $Y$ be a finite set of answers and $\mu$ a logging policy on $Y$ that charges every
answer: $\mu(y) > 0$ and $\sum_y \mu(y) = 1$. The data are $n$ answers $y_1, \dots, y_n$ drawn
independently from $\mu$, each with its reward $r(y_i)$, where $r : Y \to \mathbb{R}$. For a real
function $\pi$ on $Y$, the weight of an answer is $w(y) = \pi(y)/\mu(y)$, the value of $\pi$ is
$V(\pi) = \sum_y \pi(y) r(y)$, and its coverage is $M(\pi) = \sum_y \pi(y)^2/\mu(y)$; for
$\gamma \in \mathbb{R}$ the smoothed estimate is
$\hat V_\gamma(\pi) = \frac1n \sum_{i=1}^n w(y_i) r(y_i)/(1 + \gamma w(y_i))$, with
$\hat V_\gamma(\pi) = 0$ for $n = 0$; a quotient by $0$ is $0$. Let $n \ge 1$. Then:

1. $\mathbb{E}\, \hat V_\gamma(\pi) = \sum_y \pi(y) r(y)/(1 + \gamma \pi(y)/\mu(y))$;
2. if $\pi \ge 0$, $0 \le r \le 1$ and $\gamma \ge 0$, then
   $V(\pi) - \gamma M(\pi) \le \mathbb{E}\, \hat V_\gamma(\pi) \le V(\pi)$.

Source: derived here. Background: G. Neu, *Explore no more: Improved high-probability regret bounds
for non-stochastic bandits*, NeurIPS 2015 (not read; unverified); G. Gabbianelli, G. Neu and M.
Papini, *Importance-Weighted Offline Learning Done Right*, ALT 2024 (not read; unverified). -/
theorem smoothedEstimate_mean {n : ℕ} (hn : n ≠ 0) (γ : ℝ) {μ : Y → ℝ} (hμ : ∀ y, 0 < μ y)
    (hμ1 : ∑ y, μ y = 1) (π r : Y → ℝ) :
    expectation (fun ys : Fin n → Y ↦ ∏ d, μ (ys d)) (smoothedEstimate γ μ π r) =
      ∑ y, π y * r y / (1 + γ * (π y / μ y)) ∧
    ((∀ y, 0 ≤ π y) → (∀ y, 0 ≤ r y ∧ r y ≤ 1) → 0 ≤ γ →
      ∑ y, π y * r y - γ * ∑ y, π y ^ 2 / μ y ≤
        expectation (fun ys : Fin n → Y ↦ ∏ d, μ (ys d)) (smoothedEstimate γ μ π r) ∧
      expectation (fun ys : Fin n → Y ↦ ∏ d, μ (ys d)) (smoothedEstimate γ μ π r) ≤
        ∑ y, π y * r y) := by
  have hE : expectation (fun ys : Fin n → Y ↦ ∏ d, μ (ys d)) (smoothedEstimate γ μ π r) =
      ∑ y, π y * r y / (1 + γ * (π y / μ y)) := by
    rw [expectation_smoothedEstimate hn γ hμ1 π r, expectation]
    refine sum_congr rfl fun y _ ↦ ?_
    field_simp [(hμ y).ne']
  refine ⟨hE, fun hπ hr hγ ↦ ?_⟩
  rw [hE, mul_sum, ← sum_sub_distrib]
  constructor
  · refine sum_le_sum fun y _ ↦ ?_
    have hw : 0 ≤ π y / μ y := div_nonneg (hπ y) (hμ y).le
    have hD : 0 < 1 + γ * (π y / μ y) := by nlinarith
    have hsq : π y ^ 2 / μ y = π y * (π y / μ y) := by ring
    rw [hsq, le_div_iff₀ hD]
    have hρ := hr y
    have hpw := mul_nonneg (hπ y) hw
    have : 0 ≤ γ * (π y * (π y / μ y)) * (1 - r y) + γ ^ 2 * (π y * (π y / μ y)) * (π y / μ y) :=
      add_nonneg (mul_nonneg (mul_nonneg hγ hpw) (by linarith [hρ.2]))
        (mul_nonneg (mul_nonneg (sq_nonneg γ) hpw) hw)
    nlinarith
  · refine sum_le_sum fun y _ ↦ ?_
    have hw : 0 ≤ π y / μ y := div_nonneg (hπ y) (hμ y).le
    exact div_le_self (mul_nonneg (hπ y) (hr y).1) (by nlinarith)

/-- **For answers drawn from a logging policy that charges every answer and a policy $\pi \ge 0$
with rewards in $[0, 1]$, for $\gamma > 0$ and $\delta > 0$, the smoothed estimate exceeds the value
by $\log(1/\delta)/(2\gamma n)$ or more with probability at most $\delta$.** Let $Y$ be a finite set
of answers and $\mu$ a logging policy on $Y$ that charges every answer: $\mu(y) > 0$ and
$\sum_y \mu(y) = 1$. The data are $n$ answers $y_1, \dots, y_n$ drawn independently from $\mu$, each
with its reward $r(y_i)$, where $r : Y \to \mathbb{R}$. For a real function $\pi$ on $Y$, the weight
of an answer is $w(y) = \pi(y)/\mu(y)$, the value of $\pi$ is $V(\pi) = \sum_y \pi(y) r(y)$, and its
coverage is $M(\pi) = \sum_y \pi(y)^2/\mu(y)$; for $\gamma \in \mathbb{R}$ the smoothed estimate is
$\hat V_\gamma(\pi) = \frac1n \sum_{i=1}^n w(y_i) r(y_i)/(1 + \gamma w(y_i))$, with
$\hat V_\gamma(\pi) = 0$ for $n = 0$. Let $n \ge 1$, $\gamma > 0$, $\delta > 0$, $\pi \ge 0$ and
$0 \le r \le 1$. Then the probability that
$\hat V_\gamma(\pi) \ge V(\pi) + \log(1/\delta)/(2\gamma n)$ is at most $\delta$, whatever the
largest weight.

Source: derived here. Background: G. Neu, *Explore no more: Improved high-probability regret bounds
for non-stochastic bandits*, NeurIPS 2015 (not read; unverified); G. Gabbianelli, G. Neu and M.
Papini, *Importance-Weighted Offline Learning Done Right*, ALT 2024 (not read; unverified). -/
theorem smoothedEstimate_rarely_above {n : ℕ} (hn : n ≠ 0) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    {μ π r : Y → ℝ} (hμ : ∀ y, 0 < μ y) (hμ1 : ∑ y, μ y = 1) (hπ : ∀ y, 0 ≤ π y)
    (hr : ∀ y, 0 ≤ r y ∧ r y ≤ 1) :
    prob (fun ys : Fin n → Y ↦ ∏ d, μ (ys d)) (univ.filter fun ys ↦
      ∑ y, π y * r y + Real.log (1 / δ) / (2 * γ * n) ≤ smoothedEstimate γ μ π r ys) ≤ δ := by
  set g : Y → ℝ := fun y ↦ π y / μ y * r y / (1 + γ * (π y / μ y)) with hg
  set V := ∑ y, π y * r y with hV
  set L := Real.log (1 / δ) with hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  -- one draw: `exp (2γ g) ≤ 1 + 2γ w r`
  have hpt : ∀ y, Real.exp (2 * γ * g y) ≤ 1 + 2 * γ * (π y / μ y * r y) := by
    intro y
    have hw : 0 ≤ π y / μ y := div_nonneg (hπ y) (hμ y).le
    set u := γ * (π y / μ y * r y) with hu
    have hu0 : 0 ≤ u := mul_nonneg hγ.le (mul_nonneg hw (hr y).1)
    have hle : 2 * γ * g y ≤ 2 * u / (1 + u) := by
      have heq : 2 * γ * g y = 2 * u / (1 + γ * (π y / μ y)) := by
        simp only [hg, hu]
        ring
      have h1 : u ≤ γ * (π y / μ y) := by
        have := mul_le_mul_of_nonneg_left (hr y).2 (mul_nonneg hγ.le hw)
        simp only [hu]
        nlinarith
      rw [heq]
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    calc Real.exp (2 * γ * g y) ≤ Real.exp (Real.log (1 + 2 * u)) :=
          Real.exp_le_exp.2 (hle.trans (two_mul_div_le_log hu0))
      _ = 1 + 2 * u := Real.exp_log (by linarith)
      _ = 1 + 2 * γ * (π y / μ y * r y) := by rw [hu]; ring
  have hone : expectation μ (fun y ↦ Real.exp (2 * γ * g y)) ≤ Real.exp (2 * γ * V) := by
    calc expectation μ (fun y ↦ Real.exp (2 * γ * g y))
        ≤ ∑ y, μ y * (1 + 2 * γ * (π y / μ y * r y)) :=
          sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hpt y) (hμ y).le
      _ = 1 + 2 * γ * V := by
          simp only [mul_add, mul_one, sum_add_distrib, hμ1, hV, mul_sum]
          congr 1
          refine sum_congr rfl fun y _ ↦ ?_
          field_simp [(hμ y).ne']
      _ ≤ Real.exp (2 * γ * V) := by linarith [Real.add_one_le_exp (2 * γ * V)]
  have hnn : 0 ≤ expectation μ (fun y ↦ Real.exp (2 * γ * g y)) :=
    sum_nonneg fun y _ ↦ mul_nonneg (hμ y).le (Real.exp_pos _).le
  have hall : expectation (fun ys : Fin n → Y ↦ ∏ d, μ (ys d))
      (fun ys ↦ Real.exp (∑ d, 2 * γ * g (ys d))) ≤ Real.exp (n * (2 * γ * V)) := by
    rw [expectation_exp_sum μ fun y ↦ 2 * γ * g y]
    calc (expectation μ fun y ↦ Real.exp (2 * γ * g y)) ^ n
        ≤ Real.exp (2 * γ * V) ^ n := pow_le_pow_left₀ hnn hone n
      _ = Real.exp (n * (2 * γ * V)) := by rw [← Real.exp_nat_mul]
  have hP : ∀ ys : Fin n → Y, 0 ≤ ∏ d, μ (ys d) := fun ys ↦ prod_nonneg fun d _ ↦ (hμ _).le
  refine (prob_le_expectation_div (F := fun ys ↦ Real.exp (∑ d, 2 * γ * g (ys d))) hP
    (fun ys ↦ (Real.exp_pos _).le) _ (Real.exp_pos (n * (2 * γ * V) + L)) fun ys hys ↦ ?_).trans ?_
  · rw [mem_filter] at hys
    have hsum := card_mul_sampleMean_fin fun d ↦ g (ys d)
    refine Real.exp_le_exp.2 ?_
    rw [← mul_sum, ← hsum]
    have h := mul_le_mul_of_nonneg_left hys.2 (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * γ) hn0.le)
    have hcancel : 2 * γ * n * (V + L / (2 * γ * n)) = n * (2 * γ * V) + L := by
      field_simp
    change 2 * γ * n * (V + L / (2 * γ * n)) ≤ 2 * γ * n * smoothedEstimate γ μ π r ys at h
    rw [hcancel] at h
    have : smoothedEstimate γ μ π r ys = sampleMean fun d ↦ g (ys d) := rfl
    rw [this] at h
    linarith
  · rw [div_le_iff₀ (Real.exp_pos _)]
    refine hall.trans (le_of_eq ?_)
    rw [Real.exp_add, hL, one_div, Real.log_inv, Real.exp_neg, Real.exp_log hδ]
    field_simp

/-- **For answers drawn from a logging policy that charges every answer, policies $\pi_k \ge 0$ and
rewards in $[0, 1]$, for $\gamma > 0$ and $\delta > 0$, choosing the largest of $N$ smoothed
estimates loses, against each candidate $j$, at most
$\gamma M_j + \sqrt{2 M_j \log(1/\delta)/n} + \log(N/\delta)/(2\gamma n)$, with probability at least
$1 - 2\delta$; the bound depends on the coverage of candidate $j$ only.** Let $Y$ be a finite set of
answers and $\mu$ a logging policy on $Y$ that charges every answer: $\mu(y) > 0$ and
$\sum_y \mu(y) = 1$. The data are $n$ answers $y_1, \dots, y_n$ drawn independently from $\mu$, each
with its reward $r(y_i)$, where $r : Y \to \mathbb{R}$. For a real function $\pi$ on $Y$, the weight
of an answer is $w(y) = \pi(y)/\mu(y)$, the value of $\pi$ is $V(\pi) = \sum_y \pi(y) r(y)$, and its
coverage is $M(\pi) = \sum_y \pi(y)^2/\mu(y)$; for $\gamma \in \mathbb{R}$ the smoothed estimate is
$\hat V_\gamma(\pi) = \frac1n \sum_{i=1}^n w(y_i) r(y_i)/(1 + \gamma w(y_i))$, with
$\hat V_\gamma(\pi) = 0$ for $n = 0$. Let $n \ge 1$, $\gamma > 0$, $\delta > 0$, $0 \le r \le 1$,
and let $\pi_1, \dots, \pi_N \ge 0$ be the candidates, with coverages $M_k = M(\pi_k)$. Let $\hat k$
choose, from the data, a candidate with the largest smoothed estimate:
$\hat V_\gamma(\pi_k) \le \hat V_\gamma(\pi_{\hat k})$ for every $k$. Then for every candidate $j$,
with probability at least $1 - 2\delta$,
$$V(\pi_{\hat k}) \ge V(\pi_j) - \varepsilon_j, \qquad
\varepsilon_j = \gamma M_j + \sqrt{2 M_j \log(1/\delta)/n} + \frac{\log(N/\delta)}{2\gamma n}.$$
For $\delta \ge 1/2$ this probability bound is empty; the square root of a negative number, for
$\delta > 1$, is $0$.

Source: derived here. Background: G. Neu, *Explore no more: Improved high-probability regret bounds
for non-stochastic bandits*, NeurIPS 2015 (not read; unverified); G. Gabbianelli, G. Neu and M.
Papini, *Importance-Weighted Offline Learning Done Right*, ALT 2024 (not read; unverified). -/
theorem smoothedEstimate_choice {n N : ℕ} (hn : n ≠ 0) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    {μ r : Y → ℝ} (hμ : ∀ y, 0 < μ y) (hμ1 : ∑ y, μ y = 1) (hr : ∀ y, 0 ≤ r y ∧ r y ≤ 1)
    (π : Fin N → Y → ℝ) (hπ : ∀ k y, 0 ≤ π k y) (choice : (Fin n → Y) → Fin N)
    (hchoice : ∀ ys k, smoothedEstimate γ μ (π k) r ys ≤
      smoothedEstimate γ μ (π (choice ys)) r ys)
    (j : Fin N) :
    1 - 2 * δ ≤ prob (fun ys : Fin n → Y ↦ ∏ d, μ (ys d)) (univ.filter fun ys ↦
      ∑ y, π j y * r y - γ * ∑ y, π j y ^ 2 / μ y -
        √(2 * (∑ y, π j y ^ 2 / μ y) * Real.log (1 / δ) / n) - Real.log (N / δ) / (2 * γ * n) ≤
        ∑ y, π (choice ys) y * r y) := by
  set p : (Fin n → Y) → ℝ := fun ys ↦ ∏ d, μ (ys d) with hp
  have hP : ∀ ys, 0 ≤ p ys := fun ys ↦ prod_nonneg fun d _ ↦ (hμ _).le
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos j
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  -- large values of `δ` are trivial
  by_cases hδ2 : 1 / 2 < δ
  · have h0 : 0 ≤ prob p (univ.filter fun ys ↦
        ∑ y, π j y * r y - γ * ∑ y, π j y ^ 2 / μ y -
          √(2 * (∑ y, π j y ^ 2 / μ y) * Real.log (1 / δ) / n) -
            Real.log (N / δ) / (2 * γ * n) ≤ ∑ y, π (choice ys) y * r y) :=
      sum_nonneg fun ys _ ↦ hP ys
    linarith
  push Not at hδ2
  set LN := Real.log (N / δ) / (2 * γ * n) with hLN
  set M := ∑ y, π j y ^ 2 / μ y with hM
  set ε := √(2 * M * Real.log (1 / δ) / n) with hε
  set g : Y → ℝ := fun y ↦ π j y / μ y * r y / (1 + γ * (π j y / μ y)) with hg
  -- the event that some estimate is too high
  set A := univ.filter fun ys : Fin n → Y ↦ ∃ k, ∑ y, π k y * r y + LN ≤
    smoothedEstimate γ μ (π k) r ys with hA
  -- the event that the estimate of the comparator is too low
  set B := univ.filter fun ys : Fin n → Y ↦
    sampleMean (fun d ↦ g (ys d)) < expectation μ g - ε with hB
  have hAprob : prob p A ≤ δ := by
    calc prob p A ≤ ∑ k : Fin N, prob p (univ.filter fun ys ↦
          ∑ y, π k y * r y + Real.log (1 / (δ / N)) / (2 * γ * n) ≤
            smoothedEstimate γ μ (π k) r ys) := by
          rw [prob, hA, sum_filter]
          simp only [prob, sum_filter]
          rw [sum_comm]
          refine sum_le_sum fun ys _ ↦ ?_
          have hlog : Real.log (1 / (δ / N)) = Real.log (N / δ) := by rw [one_div_div]
          set F : Fin N → ℝ := fun k ↦ if ∑ y, π k y * r y +
            Real.log (1 / (δ / N)) / (2 * γ * n) ≤ smoothedEstimate γ μ (π k) r ys then
            p ys else 0 with hF
          have hF0 : ∀ k, 0 ≤ F k := fun k ↦ by
            simp only [hF]
            split_ifs
            · exact hP ys
            · exact le_rfl
          change _ ≤ ∑ k, F k
          split_ifs with h
          · obtain ⟨k, hk⟩ := h
            have hFk : F k = p ys := by
              have hk' : ∑ y, π k y * r y + Real.log (1 / (δ / N)) / (2 * γ * n) ≤
                  smoothedEstimate γ μ (π k) r ys := by rw [hlog]; exact hk
              simp only [hF, hk', ↓reduceIte]
            rw [← hFk]
            exact single_le_sum (fun k _ ↦ hF0 k) (mem_univ k)
          · exact sum_nonneg fun k _ ↦ hF0 k
      _ ≤ ∑ _k : Fin N, δ / N := sum_le_sum fun k _ ↦
          smoothedEstimate_rarely_above hn hγ (div_pos hδ hN) hμ hμ1 (hπ k) hr
      _ = δ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hBprob : prob p B ≤ δ := by
    by_cases hM0 : M = 0
    · -- the comparator is zero, and its estimate is never too low
      have hzero : ∀ y, π j y = 0 := by
        intro y
        have h := (sum_eq_zero_iff_of_nonneg fun y _ ↦
          div_nonneg (sq_nonneg (π j y)) (hμ y).le).1 hM0 y (mem_univ y)
        rcases div_eq_zero_iff.1 h with h | h
        · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
        · exact absurd h (hμ y).ne'
      have hB0 : B = ∅ := by
        refine filter_eq_empty_iff.2 fun ys _ ↦ ?_
        simp only [hg, hzero, zero_div, zero_mul, expectation, mul_zero, sum_const_zero,
          sampleMean_eq_sum_div, zero_div]
        simp only [zero_sub, not_lt, neg_nonpos]
        exact Real.sqrt_nonneg _
      rw [hB0, prob, sum_empty]
      exact hδ.le
    · have hM0' : 0 < M := lt_of_le_of_ne (sum_nonneg fun y _ ↦
        div_nonneg (sq_nonneg _) (hμ y).le) (Ne.symm hM0)
      refine prob_sampleMean_lt hn (fun y ↦ (hμ y).le) hμ1 (fun y ↦ ?_) hM0' ?_ hδ (by linarith)
      · exact (smoothed_term_bounds hγ.le (hμ y) (hπ j y) (hr y)).1
      · refine sum_le_sum fun y _ ↦ ?_
        have hb := smoothed_term_bounds hγ.le (hμ y) (hπ j y) (hr y)
        have hsq : g y ^ 2 ≤ (π j y / μ y) ^ 2 := pow_le_pow_left₀ hb.1 hb.2 2
        calc μ y * g y ^ 2 ≤ μ y * (π j y / μ y) ^ 2 := mul_le_mul_of_nonneg_left hsq (hμ y).le
          _ = π j y ^ 2 / μ y := by field_simp [(hμ y).ne']
  -- outside both events the choice is good
  have hgood : ∀ ys, (¬ ∃ k, ∑ y, π k y * r y + LN ≤ smoothedEstimate γ μ (π k) r ys) →
      ¬ (sampleMean (fun d ↦ g (ys d)) < expectation μ g - ε) →
      ∑ y, π j y * r y - γ * M - ε - LN ≤ ∑ y, π (choice ys) y * r y := by
    intro ys hAy hBy
    push Not at hAy hBy
    have h1 := hAy (choice ys)
    have h2 := hchoice ys j
    have h3 : expectation μ g = expectation (fun ys : Fin n → Y ↦ ∏ d, μ (ys d))
        (smoothedEstimate γ μ (π j) r) := (expectation_smoothedEstimate hn γ hμ1 (π j) r).symm
    have h4 := ((smoothedEstimate_mean hn γ hμ hμ1 (π j) r).2 (hπ j) hr hγ.le).1
    have h5 : smoothedEstimate γ μ (π j) r ys = sampleMean fun d ↦ g (ys d) := rfl
    linarith
  have hcompl : prob p (univ.filter fun ys ↦ ¬ (∑ y, π j y * r y - γ * M - ε - LN ≤
      ∑ y, π (choice ys) y * r y)) ≤ prob p A + prob p B := by
    rw [prob, prob, prob, hA, hB, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun ys _ ↦ ?_
    have h0 := hP ys
    by_cases hAy : ∃ k, ∑ y, π k y * r y + LN ≤ smoothedEstimate γ μ (π k) r ys
    · simp only [hAy, ↓reduceIte]
      split_ifs <;> linarith
    · by_cases hBy : sampleMean (fun d ↦ g (ys d)) < expectation μ g - ε
      · simp only [hBy, ↓reduceIte]
        split_ifs <;> linarith
      · have hT := hgood ys hAy hBy
        simp only [hT, hAy, hBy, not_true_eq_false, ↓reduceIte, add_zero, le_refl]
  have htot := prob_filter_add_not hμ1 (fun ys : Fin n → Y ↦
    ∑ y, π j y * r y - γ * M - ε - LN ≤ ∑ y, π (choice ys) y * r y)
  linarith

/-- **In an example, with $n \ge 2$ answers drawn from a logging policy that depends on $n$, the
unsmoothed estimates rank two policies whose values differ by $1/2$ in the wrong order with
probability exactly $1 - (2 - 1/n)(1 - 1/n)^{n - 1}$, which is at least $1/4$.** Let $n \ge 2$ and
let two answers $a, b$ be drawn independently $n$ times from the logging policy
$\mu = (1 - 1/n, 1/n)$, with the rewards $r(a) = 1$ and $r(b) = 1/2$. The policy that always gives
$a$ has the value $1$, and the policy that always gives $b$ has the value $1/2$. With the weights
$w(y) = \pi(y)/\mu(y)$, the plain importance-weighted estimate of a policy $\pi$ is
$\frac1n \sum_{i=1}^n w(y_i) r(y_i)$. Then:

1. the two values are $1$ and $1/2$;
2. the probability that the estimate of the second policy is larger than that of the first is
   exactly $1 - (2 - 1/n)(1 - 1/n)^{n - 1}$;
3. this probability is at least $1/4$.

Source: derived here. Background: G. Neu, *Explore no more: Improved high-probability regret bounds
for non-stochastic bandits*, NeurIPS 2015 (not read; unverified); G. Gabbianelli, G. Neu and M.
Papini, *Importance-Weighted Offline Learning Done Right*, ALT 2024 (not read; unverified). -/
theorem unsmoothedEstimate_wrong_order {n : ℕ} (hn : 2 ≤ n) :
    (∑ y, ![1, 0] y * ![1, 1 / 2] y = (1 : ℝ) ∧ ∑ y, ![0, 1] y * ![1, 1 / 2] y = (1 / 2 : ℝ)) ∧
    prob (fun ys : Fin n → Fin 2 ↦ ∏ d, ![1 - 1 / (n : ℝ), 1 / n] (ys d)) (univ.filter fun ys ↦
      smoothedEstimate 0 ![1 - 1 / (n : ℝ), 1 / n] ![1, 0] ![1, 1 / 2] ys <
        smoothedEstimate 0 ![1 - 1 / (n : ℝ), 1 / n] ![0, 1] ![1, 1 / 2] ys) =
      1 - (2 - 1 / (n : ℝ)) * (1 - 1 / n) ^ (n - 1) ∧
    1 / 4 ≤ 1 - (2 - 1 / (n : ℝ)) * (1 - 1 / n) ^ (n - 1) := by
  set μ : Fin 2 → ℝ := ![1 - 1 / (n : ℝ), 1 / n] with hμ
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hμ0 : 0 < μ 0 := by
    simp only [hμ, Matrix.cons_val_zero, sub_pos]
    rw [div_lt_one hn0]
    exact hn1
  have hμ1 : 0 < μ 1 := by simp [hμ, hn0]
  have hsum : ∑ y, μ y = 1 := by simp [hμ, Fin.sum_univ_two]
  set p : (Fin n → Fin 2) → ℝ := fun ys ↦ ∏ d, μ (ys d) with hp
  -- the number of draws of the second answer
  set c : (Fin n → Fin 2) → ℕ := fun ys ↦ (univ.filter fun d ↦ ys d = 1).card with hc
  have two : ∀ q : Fin 2, q = 0 ∨ q = 1 := by decide
  have hc0 : ∀ ys : Fin n → Fin 2, ((univ.filter fun d ↦ ys d = 0).card : ℝ) = n - c ys := by
    intro ys
    have h := card_filter_add_card_filter_not (s := univ) (fun d ↦ ys d = 1)
    have hneg : (univ.filter fun d ↦ ¬ ys d = 1) = univ.filter fun d ↦ ys d = 0 := by
      ext d
      simp only [mem_filter, mem_univ, true_and]
      rcases two (ys d) with h | h <;> simp [h]
    rw [hneg, card_univ, Fintype.card_fin] at h
    have h' : ((univ.filter fun d ↦ ys d = 1).card : ℝ) + (univ.filter fun d ↦ ys d = 0).card =
        n := by exact_mod_cast h
    simp only [hc]
    linarith
  -- the two estimates
  have hest0 : ∀ ys, smoothedEstimate 0 μ ![1, 0] ![1, 1 / 2] ys = (n - c ys) / (n - 1) := by
    intro ys
    have hterm : ∀ q : Fin 2, (![1, 0] : Fin 2 → ℝ) q / μ q * (![1, 1 / 2] : Fin 2 → ℝ) q /
        (1 + 0 * ((![1, 0] : Fin 2 → ℝ) q / μ q)) = if q = 0 then (n : ℝ) / (n - 1) else 0 := by
      intro q
      rcases two q with rfl | rfl
      · simp only [hμ, Matrix.cons_val_zero, ↓reduceIte, zero_mul, add_zero, div_one, mul_one]
        field_simp
      · simp
    rw [smoothedEstimate, sampleMean_eq_sum_div]
    simp only [hterm, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, hc0,
      Fintype.card_fin]
    field_simp
  have hest1 : ∀ ys, smoothedEstimate 0 μ ![0, 1] ![1, 1 / 2] ys = c ys / 2 := by
    intro ys
    have hterm : ∀ q : Fin 2, (![0, 1] : Fin 2 → ℝ) q / μ q * (![1, 1 / 2] : Fin 2 → ℝ) q /
        (1 + 0 * ((![0, 1] : Fin 2 → ℝ) q / μ q)) = if q = 1 then (n : ℝ) / 2 else 0 := by
      intro q
      rcases two q with rfl | rfl
      · simp
      · simp only [hμ, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, div_one]
        simp
        field_simp
    rw [smoothedEstimate, sampleMean_eq_sum_div]
    simp only [hterm, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
      Fintype.card_fin]
    simp only [hc]
    field_simp
  -- the wrong order happens exactly when the second answer is drawn at least twice
  have hevent : (univ.filter fun ys ↦ smoothedEstimate 0 μ ![1, 0] ![1, 1 / 2] ys <
      smoothedEstimate 0 μ ![0, 1] ![1, 1 / 2] ys) = univ.filter fun ys ↦ 2 ≤ c ys := by
    ext ys
    simp only [mem_filter, mem_univ, true_and, hest0, hest1]
    rw [div_lt_div_iff₀ (by linarith) two_pos]
    constructor
    · intro h
      by_contra hlt
      have : c ys ≤ 1 := by omega
      have : (c ys : ℝ) ≤ 1 := by exact_mod_cast this
      nlinarith
    · intro h
      have : (2 : ℝ) ≤ c ys := by exact_mod_cast h
      nlinarith
  -- the probabilities of no draw and of exactly one draw of the second answer
  have hzero : prob p (univ.filter fun ys ↦ c ys = 0) = μ 0 ^ n := by
    have hset : (univ.filter fun ys ↦ c ys = 0) = {fun _ ↦ 0} := by
      ext ys
      simp only [mem_filter, mem_univ, true_and, mem_singleton, hc, card_eq_zero,
        filter_eq_empty_iff]
      constructor
      · intro h
        funext d
        rcases two (ys d) with h' | h'
        · exact h'
        · exact absurd h' (h (by simp))
      · rintro rfl d _
        simp
    rw [hset, prob, sum_singleton]
    simp [hp]
  have hone : prob p (univ.filter fun ys ↦ c ys = 1) = n * (μ 1 * μ 0 ^ (n - 1)) := by
    set e : Fin n → Fin n → Fin 2 := fun j d ↦ if d = j then 1 else 0 with he
    have hinj : Function.Injective e := by
      intro j j' h
      have := congrFun h j
      by_contra hne
      simp [he, hne] at this
    have hset : (univ.filter fun ys ↦ c ys = 1) = univ.image e := by
      ext ys
      simp only [mem_filter, mem_univ, true_and, mem_image, hc]
      constructor
      · intro h
        obtain ⟨j, hj⟩ := card_eq_one.1 h
        refine ⟨j, funext fun d ↦ ?_⟩
        by_cases hij : d = j
        · subst hij
          have : d ∈ univ.filter fun d ↦ ys d = 1 := by rw [hj]; exact mem_singleton_self d
          simp only [mem_filter] at this
          simp [he, this.2]
        · have : d ∉ univ.filter fun d ↦ ys d = 1 := by
            rw [hj]; exact notMem_singleton.2 hij
          simp only [mem_filter, mem_univ, true_and] at this
          simp only [he, hij, ↓reduceIte]
          rcases two (ys d) with h' | h'
          · exact h'.symm
          · exact absurd h' this
      · rintro ⟨j, rfl⟩
        rw [card_eq_one]
        refine ⟨j, ?_⟩
        ext d
        simp only [he, mem_filter, mem_univ, true_and, mem_singleton]
        split_ifs with h <;> simp [h]
    rw [hset, prob, sum_image fun j _ j' _ h ↦ hinj h]
    have hpe : ∀ j, p (e j) = μ 1 * μ 0 ^ (n - 1) := by
      intro j
      simp only [hp, he, apply_ite μ]
      rw [prod_ite, prod_const, prod_const, filter_eq', filter_ne']
      simp only [mem_univ, ↓reduceIte, card_singleton, pow_one]
      rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
    simp only [hpe, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htot := prob_filter_add_not hsum (fun ys : Fin n → Fin 2 ↦ 2 ≤ c ys)
  have hsplit : prob p (univ.filter fun ys ↦ ¬ 2 ≤ c ys) =
      prob p (univ.filter fun ys ↦ c ys = 0) + prob p (univ.filter fun ys ↦ c ys = 1) := by
    rw [prob, prob, prob, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun ys _ ↦ ?_
    by_cases h0 : c ys = 0
    · simp [h0]
    · by_cases h1 : c ys = 1
      · simp [h1]
      · have : ¬ ¬ 2 ≤ c ys := by omega
        simp [h0, h1, this]
  refine ⟨⟨by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two]⟩, ?_, quarter_le hn⟩
  rw [hevent]
  have hpn : μ 0 ^ n = μ 0 * μ 0 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hval : prob p (univ.filter fun ys ↦ 2 ≤ c ys) = 1 - (μ 0 ^ n + n * (μ 1 * μ 0 ^ (n - 1)))
    := by linarith
  rw [hval, hpn]
  simp only [hμ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

end Cslib.MachineLearning
