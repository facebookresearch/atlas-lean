/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Off-policy evaluation in a bandit: importance weighting and regression

To estimate the value `v = ∑ₐ π(a) r(a)` of a target policy `π` from `n` actions drawn from
another policy `π_D` and their rewards, importance weighting reweights the rewards by
`π(a) / π_D(a)`, and the regression estimator averages the rewards of each action.

* `error_importanceWeighting_regression`: the exact mean squared errors of both estimators, and a
  bound on the error of the regression estimator.
* `regression_minimax_noiseless`: for rewards without noise and with values in `[0, 1]`, a lower
  bound on the worst error of every estimator, and an upper bound for the regression estimator that
  is `4 K` times larger, `K` the number of actions.

## References

* [L. Li, R. Munos and Cs. Szepesvári, *Toward Minimax Off-policy Value Estimation*, Proceedings of
  the 18th International Conference on Artificial Intelligence and Statistics, PMLR 38, 608–616,
  2015][li2015toward] (read: Sections 1 and 2 and the supplementary Appendices A.1, A.4, A.6 and
  A.7).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.OffPolicyEvaluation

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

/-! ### The estimators -/

-- The number of indices `i` with `x i = a`.
@[nolint docBlame]
def count (x : Fin n → α) (a : α) : ℕ := (univ.filter fun i => x i = a).card

-- The importance weighting estimate `(1/n) ∑ᵢ π(xᵢ) yᵢ / π_D(xᵢ)`.
@[nolint docBlame]
noncomputable def importanceWeighting (πD π : α → ℝ) (x : Fin n → α) (y : Fin n → ℝ) : ℝ :=
  (∑ i, π (x i) / πD (x i) * y i) / n

-- The regression estimate `∑ₐ π(a) r̂(a)`, with `r̂(a)` the mean of the rewards of `a`, and `0`
-- for an action that does not occur.
@[nolint docBlame]
noncomputable def regression (π : α → ℝ) (x : Fin n → α) (y : Fin n → ℝ) : ℝ :=
  ∑ a, π a * ((∑ i, if x i = a then y i else 0) / count x a)

/-! ### Sums over the sequences of actions -/

omit [Fintype α] in
-- The count as a sum of indicators.
private theorem count_eq_sum (x : Fin n → α) (a : α) :
    (count x a : ℝ) = ∑ i, if x i = a then (1 : ℝ) else 0 := by
  simp [count, sum_boole]

-- A sum over the actions of the indices, grouped by action.
private theorem sum_comp_eq_sum_count (x : Fin n → α) (f : α → ℝ) :
    ∑ i, f (x i) = ∑ a, (count x a : ℝ) * f a := by
  simp only [count_eq_sum, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_ite_eq]; simp

-- The generating function of the count of `a` under independent draws.
private theorem sum_prod_mul_pow_count (πD : α → ℝ) (a : α) (t : ℝ) :
    ∑ x : Fin n → α, (∏ i, πD (x i)) * t ^ count x a =
      (∑ b, πD b * t ^ (if b = a then 1 else 0)) ^ n := by
  have h : ∀ x : Fin n → α, (∏ i, πD (x i)) * t ^ count x a =
      ∏ i, πD (x i) * t ^ (if x i = a then 1 else 0) := fun x => by
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    congr 2
    simp [count, sum_boole]
  simp only [h]
  rw [← Fintype.prod_sum (fun (_ : Fin n) b => πD b * t ^ (if b = a then 1 else 0))]
  simp

-- The weights of the other actions sum to `1 - π_D(a)`.
private theorem sum_ite_eq_one_sub {πD : α → ℝ} (h1 : ∑ b, πD b = 1) (a : α) (c : ℝ) :
    ∑ b, πD b * c ^ (if b = a then 1 else 0) = 1 - πD a + πD a * c := by
  have : ∑ b, πD b * c ^ (if b = a then 1 else 0) = ∑ b, πD b + ∑ b, if b = a then πD b * (c - 1)
      else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun b _ => by split_ifs <;> ring
  rw [this, h1, sum_ite_eq']
  simp only [mem_univ, ↓reduceIte]
  ring

omit [Fintype α] in
-- An action does not occur exactly when its count is `0`.
private theorem count_eq_zero_iff (x : Fin n → α) (a : α) : count x a = 0 ↔ a ∉ univ.image x := by
  simp [count, filter_eq_empty_iff]

-- The probability that `a` does not occur.
private theorem sum_prod_count_eq_zero {πD : α → ℝ} (h1 : ∑ b, πD b = 1) (a : α) :
    ∑ x : Fin n → α, (∏ i, πD (x i)) * (if count x a = 0 then 1 else 0) = (1 - πD a) ^ n := by
  have h := sum_prod_mul_pow_count (n := n) πD a 0
  rw [sum_ite_eq_one_sub h1, mul_zero, add_zero] at h
  rw [← h]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  by_cases hc : count x a = 0
  · simp [hc]
  · simp [hc, zero_pow hc]

-- The inverse moment: `∑ₓ P(x) / (count + 1) ≤ 1 / ((n + 1) π_D(a))`.
private theorem sum_prod_div_count_succ_le {πD : α → ℝ} (h0 : ∀ b, 0 ≤ πD b)
    (h1 : ∑ b, πD b = 1) {a : α} (ha : 0 < πD a) :
    ∑ x : Fin n → α, (∏ i, πD (x i)) / ((count x a : ℝ) + 1) ≤ 1 / ((n + 1) * πD a) := by
  have hq : 0 ≤ 1 - πD a := by
    have := single_le_sum (fun b _ => h0 b) (mem_univ a) (f := πD)
    linarith
  -- `1 / (k + 1)` is the integral of `t ^ k` over `[0, 1]`.
  have hint : ∀ k : ℕ, 1 / ((k : ℝ) + 1) = ∫ t in (0 : ℝ)..1, t ^ k := fun k => by
    rw [integral_pow]
    simp
  have hsum : ∑ x : Fin n → α, (∏ i, πD (x i)) / ((count x a : ℝ) + 1) =
      ∫ t in (0 : ℝ)..1, (1 - πD a + πD a * t) ^ n := by
    have h2 : ∀ x : Fin n → α, (∏ i, πD (x i)) / ((count x a : ℝ) + 1) =
        ∫ t in (0 : ℝ)..1, (∏ i, πD (x i)) * t ^ count x a := fun x => by
      rw [intervalIntegral.integral_const_mul, ← hint, mul_one_div]
    simp only [h2]
    rw [← intervalIntegral.integral_finsetSum fun x _ => by
      exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [sum_prod_mul_pow_count, sum_ite_eq_one_sub h1]
  rw [hsum]
  have hcomp := intervalIntegral.integral_comp_mul_add (fun t => t ^ n) ha.ne' (1 - πD a)
    (a := 0) (b := 1)
  have hrw : (fun t => (1 - πD a + πD a * t) ^ n) = fun t => (πD a * t + (1 - πD a)) ^ n :=
    funext fun t => by ring
  rw [hrw, hcomp, integral_pow, smul_eq_mul, mul_zero, zero_add,
    show πD a * 1 + (1 - πD a) = 1 by ring, one_pow, inv_mul_eq_div, div_div]
  have hq' : 0 ≤ (1 - πD a) ^ (n + 1) := pow_nonneg hq _
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

-- A weighted average of the squared weights of the actions that do not occur.
private theorem sum_weight_mul_sum {πD : α → ℝ} (h1 : ∑ b, πD b = 1) (π : α → ℝ) (c : ℝ) :
    ∑ x : Fin n → α, (∏ i, πD (x i)) * (c * ∑ a, π a ^ 2 * (if count x a = 0 then 1 else 0)) =
      c * ∑ a, π a ^ 2 * (1 - πD a) ^ n := by
  simp_rw [← sum_prod_count_eq_zero h1 (n := n), mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => by ring

/-! ### The error of the regression estimate on one data set -/

-- The regression estimate minus the value: the weighted noise minus the value of the actions that
-- do not occur.
private theorem regression_sub (π r : α → ℝ) (x : Fin n → α) (y : Fin n → ℝ) :
    regression π x y - ∑ a, π a * r a =
      ∑ i, π (x i) / count x (x i) * (y i - r (x i)) -
        ∑ a, π a * r a * (if count x a = 0 then 1 else 0) := by
  have h1 : ∀ a, (∑ i, if x i = a then y i else 0) =
      (∑ i, if x i = a then y i - r (x i) else 0) + count x a * r a := fun a => by
    rw [count_eq_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split_ifs with h <;> simp [h]
  have h2 : ∀ a, π a * (((∑ i, if x i = a then y i - r (x i) else 0) + count x a * r a) /
      count x a) = (∑ i, if x i = a then π (x i) / count x (x i) * (y i - r (x i)) else 0) +
        π a * r a * (if count x a = 0 then 0 else 1) := fun a => by
    rw [add_div, mul_add, sum_div, mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => by split_ifs with h <;> simp [h]; ring
    · by_cases hc : count x a = 0
      · simp [hc]
      · have : (count x a : ℝ) ≠ 0 := by exact_mod_cast hc
        simp only [hc, ↓reduceIte]
        field_simp
  simp only [regression, h1, h2, sum_add_distrib]
  rw [sum_comm]
  have h3 : ∀ i, (∑ a, if x i = a then π (x i) / count x (x i) * (y i - r (x i)) else 0) =
      π (x i) / count x (x i) * (y i - r (x i)) := fun i => by rw [sum_ite_eq]; simp
  simp only [h3]
  have h4 : ∑ a, π a * r a * (if count x a = 0 then (0 : ℝ) else 1) =
      ∑ a, π a * r a - ∑ a, π a * r a * (if count x a = 0 then 1 else 0) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by split_ifs <;> ring
  rw [h4]
  ring

-- Without noise, the regression estimate misses only the value of the actions that do not occur.
private theorem regression_noiseless (π r : α → ℝ) (x : Fin n → α) :
    regression π x (fun i => r (x i)) - ∑ a, π a * r a =
      -∑ a, π a * r a * (if count x a = 0 then 1 else 0) := by
  rw [regression_sub]
  simp

-- The weighted noise variances, grouped by action.
private theorem sum_sq_div_count (π σ2 : α → ℝ) (x : Fin n → α) :
    ∑ i, σ2 (x i) * (π (x i) / count x (x i)) ^ 2 = ∑ a, π a ^ 2 * σ2 a / count x a := by
  rw [sum_comp_eq_sum_count x (fun a => σ2 a * (π a / count x a) ^ 2)]
  refine sum_congr rfl fun a _ => ?_
  by_cases hc : count x a = 0
  · simp [hc]
  · have : (count x a : ℝ) ≠ 0 := by exact_mod_cast hc
    field_simp

/-! ### Rewards without noise -/

-- The sign of a coordinate: `1/2` if `r a` holds and `-1/2` otherwise.
private noncomputable def sgn (r : α → Bool) (a : α) : ℝ := if r a then 1 / 2 else -(1 / 2)

-- Flipping the coordinate `b`.
private def flip (b : α) : Equiv.Perm (α → Bool) :=
  Function.Involutive.toPerm (fun r => Function.update r b (!r b)) fun r => by
    funext c
    by_cases h : c = b
    · subst h; simp
    · simp [Function.update_of_ne h]

omit [Fintype α] in
private theorem flip_apply (b : α) (r : α → Bool) : flip b r = Function.update r b (!r b) := rfl

-- Averaging over the coordinates outside `S`: a function of the coordinates in `S` misses
-- `∑ₐ π(a) [r a]` by at least `1/4 ∑_{a ∉ S} π(a)²` on average.
private theorem sum_sq_ge_of_depends {S : Finset α} {F : (α → Bool) → ℝ}
    (hF : ∀ r r', (∀ a ∈ S, r a = r' a) → F r = F r') (π : α → ℝ) :
    (Fintype.card (α → Bool) : ℝ) / 4 * ∑ a ∈ univ.filter (· ∉ S), π a ^ 2 ≤
      ∑ r : α → Bool, (F r - ∑ a, π a * (if r a then 1 else 0)) ^ 2 := by
  set T := univ.filter (· ∉ S)
  set G : (α → Bool) → ℝ := fun r => F r - ∑ a, π a / 2 - ∑ a ∈ S, π a * sgn r a
  set Z : (α → Bool) → ℝ := fun r => ∑ a ∈ T, π a * sgn r a
  have hind : ∀ (r : α → Bool) (a : α), (if r a then (1 : ℝ) else 0) = 1 / 2 + sgn r a :=
    fun r a => by
    simp only [sgn]; split_ifs <;> norm_num
  have hsplit : ∀ r, F r - ∑ a, π a * (if r a then 1 else 0) = G r - Z r := fun r => by
    simp only [G, Z, hind, mul_add, sum_add_distrib, mul_one_div]
    rw [← sum_filter_add_sum_filter_not univ (· ∈ S) (fun a => π a * sgn r a)]
    rw [filter_mem_eq_inter, univ_inter]
    ring
  -- Flipping `b ∉ S` keeps `F` and `G` and changes the sign of coordinate `b`.
  have hsgn : ∀ (b : α) (r : α → Bool), sgn (flip b r) b = -sgn r b := fun b r => by
    simp only [flip_apply, sgn, Function.update_self]
    cases r b <;> norm_num
  have hsgn' : ∀ (b c : α) (r : α → Bool), c ≠ b → sgn (flip b r) c = sgn r c :=
    fun b c r h => by
    simp [flip_apply, sgn, Function.update_of_ne h]
  have hG : ∀ b ∉ S, ∀ r : α → Bool, G (flip b r) = G r := fun b hb r => by
    simp only [G]
    rw [hF (flip b r) r fun a ha => by
      simp [flip_apply, Function.update_of_ne (show a ≠ b from fun h => hb (h ▸ ha))]]
    congr 1
    exact sum_congr rfl fun a ha => by rw [hsgn' b a r fun h => hb (h ▸ ha)]
  have hodd : ∀ (b : α) (g : (α → Bool) → ℝ), (∀ r, g (flip b r) = -g r) → ∑ r, g r = 0 :=
    fun b g hg => by
      have h := Equiv.sum_comp (flip b) g
      simp only [hg, sum_neg_distrib] at h
      linarith
  have hGZ : ∑ r, G r * Z r = 0 := by
    simp only [Z, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun b hb => hodd b _ fun r => ?_
    rw [hG b (mem_filter.1 hb).2 r, hsgn]
    ring
  have hZZ : ∑ r, Z r ^ 2 = (Fintype.card (α → Bool) : ℝ) / 4 * ∑ a ∈ T, π a ^ 2 := by
    have h2 : ∀ r, Z r ^ 2 = ∑ b ∈ T, ∑ c ∈ T, π b * sgn r b * (π c * sgn r c) := fun r => by
      simp only [Z, sq, sum_mul_sum]
    simp only [h2]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [sum_comm, sum_eq_single b]
    · have : ∀ r, π b * sgn r b * (π b * sgn r b) = π b ^ 2 / 4 := fun r => by
        simp only [sgn]; split_ifs <;> ring
      simp only [this, sum_const, card_univ, nsmul_eq_mul]
      ring
    · intro c _ hcb
      refine hodd b _ fun r => ?_
      rw [hsgn' b c r hcb, hsgn]
      ring
    · intro h; exact absurd hb h
  simp only [hsplit]
  have : ∀ r, (G r - Z r) ^ 2 = G r ^ 2 - 2 * (G r * Z r) + Z r ^ 2 := fun r => by ring
  simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hGZ, hZZ]
  have : 0 ≤ ∑ r, G r ^ 2 := sum_nonneg fun r _ => sq_nonneg _
  linarith

/-- **Without noise, no estimator beats the regression estimator by more than a factor $4K$.** Let
$\mathcal A$ be a finite set of $K$ actions, let $\pi_D(a) \ge 0$ with $\sum_a \pi_D(a) = 1$, let
$\pi(a)$ be real weights, and let $n$ be a natural number. A data set is a sequence of $n$ actions
$x = (x_1, \dots, x_n)$, drawn independently with law $\pi_D$, so with probability
$P(x) = \prod_i \pi_D(x_i)$, and their rewards $r(x_1), \dots, r(x_n)$ for a function
$r : \mathcal A \to \mathbb R$, without noise. The value to estimate is $v = \sum_a \pi(a) r(a)$. An
estimator is a function $f$ of the actions and the rewards; its mean squared error is
$$\mathrm{MSE}(f, r) = \sum_x P(x) \bigl(f(x, (r(x_1), \dots, r(x_n))) - v\bigr)^2.$$
The regression estimator is $\sum_a \pi(a) \hat r(a)$, where $\hat r(a)$ is the mean of the rewards
of the indices with action $a$, and $0$ if $a$ does not occur. Let
$\varepsilon = \sum_a \pi(a)^2 (1 - \pi_D(a))^n$.

1. Every estimator $f$ has $\mathrm{MSE}(f, r) \ge \varepsilon / 4$ for some $r$ with values in
   $\{0, 1\}$.
2. The regression estimator has mean squared error at most $K \varepsilon$ for every $r$ with
   $|r(a)| \le 1$ for all actions $a$.

Source: [L. Li, R. Munos and Cs. Szepesvári, *Toward Minimax Off-policy Value Estimation*,
Proceedings of the 18th International Conference on Artificial Intelligence and Statistics, PMLR 38,
608–616, 2015][li2015toward] (read: Sections 1 and 2 and the supplementary Appendices A.1, A.6 and
A.7). For rewards in $[0, 1]$ and nonnegative weights $\pi(a)$, item 2 follows from its Proposition
2 (Appendix A.6) and the bound (14) in the proof of its Theorem 3 (Appendix A.7), which bounds the
error without noise by $K \sum_a \pi(a)^2 r(a)^2 (1 - \pi_D(a))^n$. Its Theorem 1, first part
(Appendix A.1), bounds the worst error of every estimator over the rewards in $[0, 1]$ from below by
$\frac14 \max_B \pi(B)^2 (1 - \pi_D(B))^n$ over the sets $B$ of actions, with
$\pi(B) = \sum_{a \in B} \pi(a)$ and $\pi_D(B)$ likewise, through the rewards equal to $0$ outside
$B$ and to $0$ or to $1$ on all of $B$; that bound and item 1 do not contain each other. Its Theorem
3 compares the regression estimator with the best possible error up to the factor $C + 250$ of its
(6), with $C \le 4 K^2$, when its condition (2) on the variances holds, and shows that a factor of
order $K$ is needed. Derived here: item 1, by averaging over all rewards in $\{0, 1\}^{\mathcal A}$,
since an estimate does not depend on the rewards of the actions absent from the data, as in Appendix
A.1; item 2 for rewards and weights of any sign; and the factor $4 K$. -/
theorem regression_minimax_noiseless {πD : α → ℝ} (h0 : ∀ a, 0 ≤ πD a) (h1 : ∑ a, πD a = 1)
    (π : α → ℝ) :
    (∀ f : (Fin n → α) → (Fin n → ℝ) → ℝ, ∃ r : α → ℝ, (∀ a, r a = 0 ∨ r a = 1) ∧
      (∑ a, π a ^ 2 * (1 - πD a) ^ n) / 4 ≤
        ∑ x : Fin n → α, (∏ i, πD (x i)) * (f x (fun i => r (x i)) - ∑ a, π a * r a) ^ 2) ∧
    ∀ r : α → ℝ, (∀ a, |r a| ≤ 1) →
      ∑ x : Fin n → α, (∏ i, πD (x i)) *
          (regression π x (fun i => r (x i)) - ∑ a, π a * r a) ^ 2 ≤
        Fintype.card α * ∑ a, π a ^ 2 * (1 - πD a) ^ n := by
  have hw : ∀ x : Fin n → α, 0 ≤ ∏ i, πD (x i) := fun x => prod_nonneg fun i _ => h0 _
  refine ⟨fun f => ?_, fun r hr => ?_⟩
  · -- The average over all rewards in `{0, 1}`.
    set ρ : (α → Bool) → α → ℝ := fun b a => if b a then 1 else 0
    set mse : (α → Bool) → ℝ := fun b => ∑ x : Fin n → α, (∏ i, πD (x i)) *
      (f x (fun i => ρ b (x i)) - ∑ a, π a * ρ b a) ^ 2
    have hstep : ∀ x : Fin n → α, (Fintype.card (α → Bool) : ℝ) / 4 *
        ∑ a, π a ^ 2 * (if count x a = 0 then 1 else 0) ≤
          ∑ b, (f x (fun i => ρ b (x i)) - ∑ a, π a * ρ b a) ^ 2 := fun x => by
      have h := sum_sq_ge_of_depends (S := univ.image x)
        (F := fun b => f x (fun i => ρ b (x i))) (fun b b' h => by
          congr 1
          funext i
          simp only [ρ, h (x i) (mem_image_of_mem x (mem_univ i))]) π
      rw [sum_filter] at h
      convert h using 2
      refine sum_congr rfl fun a _ => ?_
      by_cases hc : count x a = 0
      · have hm := (count_eq_zero_iff x a).1 hc
        simp only [hc, hm, ↓reduceIte, not_false_eq_true, mul_one]
      · have hm : ¬a ∉ univ.image x := fun h => hc ((count_eq_zero_iff x a).2 h)
        simp only [hc, hm, ↓reduceIte, mul_zero]
    have havg : (Fintype.card (α → Bool) : ℝ) * ((∑ a, π a ^ 2 * (1 - πD a) ^ n) / 4) ≤
        ∑ b, mse b := by
      have h1' : ∑ b, mse b = ∑ x : Fin n → α, (∏ i, πD (x i)) *
          ∑ b, (f x (fun i => ρ b (x i)) - ∑ a, π a * ρ b a) ^ 2 := by
        simp only [mse, mul_sum]
        rw [sum_comm]
      calc (Fintype.card (α → Bool) : ℝ) * ((∑ a, π a ^ 2 * (1 - πD a) ^ n) / 4)
          = ∑ x : Fin n → α, (∏ i, πD (x i)) * ((Fintype.card (α → Bool) : ℝ) / 4 *
              ∑ a, π a ^ 2 * (if count x a = 0 then 1 else 0)) := by
            rw [sum_weight_mul_sum h1]
            ring
        _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep x) (hw x)
        _ = _ := h1'.symm
    by_contra hcon
    push Not at hcon
    have hlt : ∀ b, mse b < (∑ a, π a ^ 2 * (1 - πD a) ^ n) / 4 := fun b =>
      hcon (ρ b) fun a => by simp only [ρ]; split_ifs <;> simp
    have := sum_lt_sum_of_nonempty univ_nonempty fun b (_ : b ∈ univ) => hlt b
    simp only [sum_const, card_univ, nsmul_eq_mul] at this
    linarith
  · -- The regression estimate misses only the actions that do not occur.
    calc ∑ x : Fin n → α, (∏ i, πD (x i)) *
          (regression π x (fun i => r (x i)) - ∑ a, π a * r a) ^ 2
        ≤ ∑ x : Fin n → α, (∏ i, πD (x i)) *
          (Fintype.card α * ∑ a, π a ^ 2 * (if count x a = 0 then 1 else 0)) :=
          sum_le_sum fun x _ => by
            refine mul_le_mul_of_nonneg_left ?_ (hw x)
            rw [regression_noiseless, neg_sq]
            refine (sq_sum_le_card_mul_sum_sq (s := univ)).trans ?_
            rw [card_univ]
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (by positivity)
            have hr2 : r a ^ 2 ≤ 1 := by
              have := hr a
              nlinarith [abs_nonneg (r a), sq_abs (r a)]
            split_ifs
            · nlinarith [sq_nonneg (π a)]
            · simp
      _ = Fintype.card α * ∑ a, π a ^ 2 * (1 - πD a) ^ n := sum_weight_mul_sum h1 π _

/-! ### Independent pairs of an action and a reward -/

section Probability

open MeasureTheory ProbabilityTheory

variable [MeasurableSpace α] [MeasurableSingletonClass α]
  {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype α] [DecidableEq α] in
-- A function of the actions is measurable and bounded, hence integrable.
private theorem integrable_comp_actions [Finite α] {A : Fin n → Ω → α}
    (hA : ∀ i, Measurable (A i)) (h : (Fin n → α) → ℝ) :
    Integrable (fun ω => h (fun i => A i ω)) μ := by
  have := Fintype.ofFinite α
  refine Integrable.of_bound ((measurable_of_countable h).comp
    (Measurable.of_eval hA)).aestronglyMeasurable (∑ x, |h x|) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact single_le_sum (f := fun x => |h x|) (fun x _ => abs_nonneg _) (mem_univ _)

omit [DecidableEq α] in
-- The expectation of a function of independent actions is a sum over the sequences of actions.
private theorem integral_comp_actions {A : Fin n → Ω → α} (hA : ∀ i, Measurable (A i))
    (hind : iIndepFun A μ) {πD : α → ℝ} (hlaw : ∀ i a, μ.real {ω | A i ω = a} = πD a)
    (h : (Fin n → α) → ℝ) :
    ∫ ω, h (fun i => A i ω) ∂μ = ∑ x : Fin n → α, (∏ i, πD (x i)) * h x := by
  have hmeas : ∀ x : Fin n → α, MeasurableSet {ω | ∀ i, A i ω = x i} := fun x => by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => hA i (measurableSet_singleton (x i))
  have hpt : ∀ ω, h (fun i => A i ω) = ∑ x : Fin n → α,
      {ω | ∀ i, A i ω = x i}.indicator (fun _ => h x) ω := fun ω => by
    rw [sum_eq_single (fun i => A i ω)]
    · simp [Set.indicator]
    · intro x _ hx
      refine Set.indicator_of_notMem (fun hmem => hx ?_) _
      exact funext fun i => (hmem i).symm
    · simp
  simp_rw [hpt]
  rw [integral_finsetSum _ fun x _ => (integrable_const _).indicator (hmeas x)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_indicator (hmeas x), setIntegral_const, smul_eq_mul]
  congr 1
  have h1 : {ω | ∀ i, A i ω = x i} = ⋂ i ∈ (univ : Finset (Fin n)), A i ⁻¹' {x i} := by
    ext ω; simp
  rw [measureReal_def, h1, hind.measure_inter_preimage_eq_mul univ fun i _ =>
    measurableSet_singleton _, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => hlaw i (x i)

omit [Fintype α] [DecidableEq α] [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
-- The pair of index `i` is independent of the other pairs.
private theorem indepFun_rest {P : Fin n → Ω → α × ℝ} (hP : ∀ i, Measurable (P i))
    (hind : iIndepFun P μ) (i : Fin n) :
    IndepFun (P i) (fun ω (j : univ.erase i) => P j ω) μ := by
  have h := hind.indepFun_finset {i} (univ.erase i) (by simp) hP
  exact h.comp (measurable_pi_apply (⟨i, mem_singleton_self i⟩ : ({i} : Finset (Fin n))))
    measurable_id

-- The actions of the other pairs, with the action `a` at index `i`.
private def fill (i : Fin n) (a : α) (q : univ.erase i → α × ℝ) : Fin n → α :=
  fun j => if h : j = i then a else (q ⟨j, mem_erase.2 ⟨h, mem_univ j⟩⟩).1

omit [Fintype α] [DecidableEq α] [MeasurableSingletonClass α] in
private theorem measurable_fill (i : Fin n) (a : α) : Measurable (fill i a) := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j = i
  · simp only [fill, h, dite_true]
    exact measurable_const
  · simp only [fill, h, dite_false]
    exact measurable_fst.comp (measurable_pi_apply _)

omit [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem fill_self (i : Fin n) (x : Fin n → α) (y : Fin n → ℝ) :
    fill i (x i) (fun j => (x j, y j)) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [fill]
  · simp [fill, h]

omit [IsProbabilityMeasure μ] in
-- Splitting along the action of index `i`, independent of the other pairs.
private theorem integral_mul_rest {P : Fin n → Ω → α × ℝ} (hP : ∀ i, Measurable (P i))
    (hind : iIndepFun P μ) (i : Fin n) {g : α × ℝ → ℝ} (hg : Measurable g)
    {Φ : α → (univ.erase i → α × ℝ) → ℝ} (hΦ : ∀ a, Measurable (Φ a))
    (hgi : ∀ a, Integrable (fun ω => g (P i ω) * (if (P i ω).1 = a then 1 else 0)) μ)
    (hΦi : ∀ a, Integrable (fun ω => Φ a (fun j => P j ω)) μ) :
    ∫ ω, g (P i ω) * Φ (P i ω).1 (fun j => P j ω) ∂μ =
      ∑ a, (∫ ω, g (P i ω) * (if (P i ω).1 = a then 1 else 0) ∂μ) *
        ∫ ω, Φ a (fun j => P j ω) ∂μ := by
  have hpt : ∀ ω, g (P i ω) * Φ (P i ω).1 (fun j => P j ω) =
      ∑ a, g (P i ω) * (if (P i ω).1 = a then 1 else 0) * Φ a (fun j => P j ω) := fun ω => by
    rw [sum_eq_single (P i ω).1]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hind' : ∀ a, IndepFun (fun ω => g (P i ω) * (if (P i ω).1 = a then 1 else 0))
      (fun ω => Φ a (fun j => P j ω)) μ := fun a => by
    have hm : Measurable fun p : α × ℝ => g p * (if p.1 = a then 1 else 0) :=
      hg.mul (Measurable.ite (measurable_fst (measurableSet_singleton a)) measurable_const
        measurable_const)
    exact (indepFun_rest hP hind i).comp hm (hΦ a)
  simp_rw [hpt]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun a _ => (hind' a).integral_fun_mul_eq_mul_integral
      (hgi a).aestronglyMeasurable (hΦi a).aestronglyMeasurable
  · exact fun a _ => (hind' a).integrable_mul (hgi a) (hΦi a)

variable {A : Fin n → Ω → α} {R : Fin n → Ω → ℝ}

omit [Fintype α] [IsProbabilityMeasure μ] in
-- The expectation of an indicator of the action of index `i`.
private theorem integral_ite_eq (hA : ∀ i, Measurable (A i)) (i : Fin n) (a : α) :
    ∫ ω, (if A i ω = a then (1 : ℝ) else 0) ∂μ = μ.real {ω | A i ω = a} := by
  rw [← integral_indicator_one (show MeasurableSet {ω | A i ω = a} from
    hA i (measurableSet_singleton a))]
  congr 1
  funext ω
  simp [Set.indicator_apply]

omit [Fintype α] [DecidableEq α] in
-- The noise of the reward of index `i` is square-integrable.
private theorem memLp_noise [Finite α] (hA : ∀ i, Measurable (A i))
    (hL2 : ∀ i, MemLp (R i) 2 μ) (r : α → ℝ) (i : Fin n) :
    MemLp (fun ω => R i ω - r (A i ω)) 2 μ := by
  have := Fintype.ofFinite α
  refine (hL2 i).sub (MemLp.of_bound ((measurable_of_countable r).comp
    (hA i)).aestronglyMeasurable (∑ a, |r a|) (ae_of_all _ fun ω => ?_))
  rw [Real.norm_eq_abs]
  exact single_le_sum (f := fun a => |r a|) (fun a _ => abs_nonneg _) (mem_univ _)

omit [Fintype α] [DecidableEq α] in
-- A function of the actions with the action of index `i` replaced is integrable.
private theorem integrable_fill [Finite α] (hA : ∀ i, Measurable (A i))
    (hR : ∀ i, Measurable (R i)) (i : Fin n) (a : α) (h : (Fin n → α) → ℝ) :
    Integrable (fun ω => h (fill i a (fun j => (A j ω, R j ω)))) μ := by
  have := Fintype.ofFinite α
  refine Integrable.of_bound ((measurable_of_countable h).comp ((measurable_fill i a).comp
    (Measurable.of_eval fun j => (hA j).prodMk (hR j)))).aestronglyMeasurable (∑ x, |h x|)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact single_le_sum (f := fun x => |h x|) (fun x _ => abs_nonneg _) (mem_univ _)

omit [Fintype α] in
-- The noise of the reward of index `i` is uncorrelated with every integrable function of the
-- other pairs and of the action of index `i`.
private theorem integral_noise_mul [Finite α] (hA : ∀ i, Measurable (A i))
    (hR : ∀ i, Measurable (R i))
    (hind : iIndepFun (fun i ω => (A i ω, R i ω)) μ) (hL2 : ∀ i, MemLp (R i) 2 μ)
    {πD r : α → ℝ} (hlaw : ∀ i a, μ.real {ω | A i ω = a} = πD a)
    (hmean : ∀ i a, ∫ ω, R i ω * (if A i ω = a then 1 else 0) ∂μ = πD a * r a) (i : Fin n)
    (G : α → (univ.erase i → α × ℝ) → ℝ) (hG : ∀ a, Measurable (G a))
    (hGi : ∀ a, Integrable (fun ω => G a (fun j => (A j ω, R j ω))) μ) :
    ∫ ω, (R i ω - r (A i ω)) * G (A i ω) (fun j => (A j ω, R j ω)) ∂μ = 0 := by
  have := Fintype.ofFinite α
  have hP : ∀ i, Measurable fun ω => (A i ω, R i ω) := fun i => (hA i).prodMk (hR i)
  have hint := (memLp_noise hA hL2 r i).integrable one_le_two
  have hbdd : ∀ a, Integrable (fun ω => (R i ω - r (A i ω)) * (if A i ω = a then 1 else 0)) μ :=
    fun a => hint.mul_bdd (Measurable.ite (hA i (measurableSet_singleton a)) measurable_const
      measurable_const).aestronglyMeasurable (c := 1) (ae_of_all _ fun ω => by
        split_ifs <;> simp)
  have h := integral_mul_rest (μ := μ) hP hind i (g := fun p => p.2 - r p.1)
    (measurable_snd.sub ((measurable_of_countable r).comp measurable_fst)) hG hbdd hGi
  simp only at h
  rw [h]
  refine sum_eq_zero fun a _ => ?_
  have hcoef : ∫ ω, (R i ω - r (A i ω)) * (if A i ω = a then 1 else 0) ∂μ = 0 := by
    have hpt : ∀ ω, (R i ω - r (A i ω)) * (if A i ω = a then (1 : ℝ) else 0) =
        R i ω * (if A i ω = a then 1 else 0) - r a * (if A i ω = a then 1 else 0) :=
      fun ω => by split_ifs with h' <;> simp [h']
    simp_rw [hpt]
    rw [integral_sub, integral_const_mul, hmean, integral_ite_eq hA, hlaw]
    · ring
    · exact ((hL2 i).integrable one_le_two).mul_bdd (Measurable.ite (hA i
        (measurableSet_singleton a)) measurable_const measurable_const).aestronglyMeasurable
        (c := 1) (ae_of_all _ fun ω => by split_ifs <;> simp)
    · exact (Integrable.const_mul (by
        exact (integrable_const 1).indicator (hA i (measurableSet_singleton a)) |>.congr
          (ae_of_all _ fun ω => by simp [Set.indicator])) _)
  rw [hcoef, zero_mul]

omit [Fintype α] in
-- The square of the noise of index `i` may be replaced by its conditional variance in front of
-- a function of the actions.
private theorem integral_noise_sq_mul [Finite α] (hA : ∀ i, Measurable (A i))
    (hR : ∀ i, Measurable (R i))
    (hind : iIndepFun (fun i ω => (A i ω, R i ω)) μ) (hL2 : ∀ i, MemLp (R i) 2 μ)
    {πD r σ2 : α → ℝ} (hlaw : ∀ i a, μ.real {ω | A i ω = a} = πD a)
    (hvar : ∀ i a, ∫ ω, (R i ω - r a) ^ 2 * (if A i ω = a then 1 else 0) ∂μ = πD a * σ2 a)
    (i : Fin n) (h : (Fin n → α) → ℝ) :
    ∫ ω, (R i ω - r (A i ω)) ^ 2 * h (fun j => A j ω) ∂μ =
      ∫ ω, σ2 (A i ω) * h (fun j => A j ω) ∂μ := by
  have := Fintype.ofFinite α
  have hP : ∀ i, Measurable fun ω => (A i ω, R i ω) := fun i => (hA i).prodMk (hR i)
  have hfill : ∀ ω, h (fun j => A j ω) = h (fill i (A i ω) (fun j => (A j ω, R j ω))) :=
    fun ω => by rw [fill_self i (fun j => A j ω) (fun j => R j ω)]
  have hΦ : ∀ a, Measurable fun q => h (fill i a q) := fun a =>
    (measurable_of_countable h).comp (measurable_fill i a)
  have hite : ∀ a, Measurable fun ω => (if A i ω = a then (1 : ℝ) else 0) := fun a =>
    Measurable.ite (hA i (measurableSet_singleton a)) measurable_const measurable_const
  have hbdd1 : ∀ a, Integrable
      (fun ω => (R i ω - r (A i ω)) ^ 2 * (if A i ω = a then 1 else 0)) μ := fun a =>
    (memLp_noise hA hL2 r i).integrable_sq.mul_bdd (hite a).aestronglyMeasurable (c := 1)
      (ae_of_all _ fun ω => by split_ifs <;> simp)
  have hbdd2 : ∀ a, Integrable (fun ω => σ2 (A i ω) * (if A i ω = a then 1 else 0)) μ := fun a =>
    (integrable_comp_actions (μ := μ) hA (fun x => σ2 (x i) * (if x i = a then 1 else 0)))
  have h1 := integral_mul_rest (μ := μ) hP hind i (g := fun p => (p.2 - r p.1) ^ 2)
    ((measurable_snd.sub ((measurable_of_countable r).comp measurable_fst)).pow_const 2) hΦ
    hbdd1 (fun a => integrable_fill hA hR i a h)
  have h2 := integral_mul_rest (μ := μ) hP hind i (g := fun p => σ2 p.1)
    ((measurable_of_countable σ2).comp measurable_fst) hΦ hbdd2
    (fun a => integrable_fill hA hR i a h)
  simp only at h1 h2
  simp_rw [hfill]
  rw [h1, h2]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  have hpt1 : ∀ ω, (R i ω - r (A i ω)) ^ 2 * (if A i ω = a then (1 : ℝ) else 0) =
      (R i ω - r a) ^ 2 * (if A i ω = a then 1 else 0) := fun ω => by
    split_ifs with h' <;> simp [h']
  have hpt2 : ∀ ω, σ2 (A i ω) * (if A i ω = a then (1 : ℝ) else 0) =
      σ2 a * (if A i ω = a then 1 else 0) := fun ω => by
    split_ifs with h' <;> simp [h']
  simp_rw [hpt1, hpt2]
  rw [hvar, integral_const_mul, integral_ite_eq hA, hlaw]
  ring

omit [Fintype α] in
-- Weighted noises are uncorrelated with every function of the actions.
private theorem integral_sum_noise_mul [Finite α] (hA : ∀ i, Measurable (A i))
    (hR : ∀ i, Measurable (R i)) (hind : iIndepFun (fun i ω => (A i ω, R i ω)) μ)
    (hL2 : ∀ i, MemLp (R i) 2 μ) {πD r : α → ℝ} (hlaw : ∀ i a, μ.real {ω | A i ω = a} = πD a)
    (hmean : ∀ i a, ∫ ω, R i ω * (if A i ω = a then 1 else 0) ∂μ = πD a * r a)
    (c : Fin n → (Fin n → α) → ℝ) :
    ∫ ω, ∑ i, (R i ω - r (A i ω)) * c i (fun j => A j ω) ∂μ = 0 := by
  have := Fintype.ofFinite α
  rw [integral_finsetSum]
  · refine sum_eq_zero fun i _ => ?_
    have hfill : ∀ ω, c i (fun j => A j ω) = c i (fill i (A i ω) (fun j => (A j ω, R j ω))) :=
      fun ω => by rw [fill_self i (fun j => A j ω) (fun j => R j ω)]
    simp_rw [hfill]
    exact integral_noise_mul hA hR hind hL2 hlaw hmean i (fun a q => c i (fill i a q))
      (fun a => (measurable_of_countable (c i)).comp (measurable_fill i a))
      (fun a => integrable_fill hA hR i a (c i))
  · intro i _
    exact ((memLp_noise hA hL2 r i).integrable one_le_two).mul_bdd
      (integrable_comp_actions hA (c i)).aestronglyMeasurable
      (c := ∑ x, |c i x|) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact single_le_sum (f := fun x => |c i x|) (fun x _ => abs_nonneg _) (mem_univ _))

omit [Fintype α] in
-- The second moment of a sum of weighted noises.
private theorem integral_sum_noise_sq [Finite α] (hA : ∀ i, Measurable (A i))
    (hR : ∀ i, Measurable (R i)) (hind : iIndepFun (fun i ω => (A i ω, R i ω)) μ)
    (hL2 : ∀ i, MemLp (R i) 2 μ) {πD r σ2 : α → ℝ}
    (hlaw : ∀ i a, μ.real {ω | A i ω = a} = πD a)
    (hmean : ∀ i a, ∫ ω, R i ω * (if A i ω = a then 1 else 0) ∂μ = πD a * r a)
    (hvar : ∀ i a, ∫ ω, (R i ω - r a) ^ 2 * (if A i ω = a then 1 else 0) ∂μ = πD a * σ2 a)
    (c : Fin n → (Fin n → α) → ℝ) :
    ∫ ω, (∑ i, (R i ω - r (A i ω)) * c i (fun j => A j ω)) ^ 2 ∂μ =
      ∫ ω, ∑ i, σ2 (A i ω) * c i (fun j => A j ω) ^ 2 ∂μ := by
  have := Fintype.ofFinite α
  have hbound : ∀ (h : (Fin n → α) → ℝ) ω, ‖h (fun j => A j ω)‖ ≤ ∑ x, |h x| := fun h ω => by
    rw [Real.norm_eq_abs]
    exact single_le_sum (f := fun x => |h x|) (fun x _ => abs_nonneg _) (mem_univ _)
  have hint : ∀ i j, Integrable (fun ω => (R i ω - r (A i ω)) * (R j ω - r (A j ω)) *
      (c i (fun k => A k ω) * c j (fun k => A k ω))) μ := fun i j =>
    ((memLp_noise hA hL2 r i).integrable_mul (memLp_noise hA hL2 r j)).mul_bdd
      (integrable_comp_actions hA (fun x => c i x * c j x)).aestronglyMeasurable
      (ae_of_all _ fun ω => hbound (fun x => c i x * c j x) ω)
  have hpt : ∀ ω, (∑ i, (R i ω - r (A i ω)) * c i (fun j => A j ω)) ^ 2 = ∑ i, ∑ j,
      (R i ω - r (A i ω)) * (R j ω - r (A j ω)) * (c i (fun k => A k ω) * c j (fun k => A k ω)) :=
      fun ω => by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j,
    integral_finsetSum _ fun i _ => integrable_comp_actions hA (fun x => σ2 (x i) * c i x ^ 2)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j, sum_eq_single i]
  · have h := integral_noise_sq_mul hA hR hind hL2 hlaw hvar i (fun x => c i x ^ 2)
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  · intro j _ hji
    have hfill : ∀ ω, c i (fun k => A k ω) * c j (fun k => A k ω) =
        (fun x => c i x * c j x) (fill i (A i ω) (fun k => (A k ω, R k ω))) := fun ω => by
      simp only [fill_self i (fun k => A k ω) (fun k => R k ω)]
    have hj : j ∈ univ.erase i := mem_erase.2 ⟨hji, mem_univ j⟩
    have h := integral_noise_mul hA hR hind hL2 hlaw hmean i
      (fun a q => ((q ⟨j, hj⟩).2 - r (q ⟨j, hj⟩).1) * (c i (fill i a q) * c j (fill i a q)))
      (fun a => ((measurable_snd.comp (measurable_pi_apply _)).sub
        ((measurable_of_countable r).comp (measurable_fst.comp (measurable_pi_apply _)))).mul
        ((measurable_of_countable (fun x => c i x * c j x)).comp (measurable_fill i a)))
      (fun a => ((memLp_noise hA hL2 r j).integrable one_le_two).mul_bdd
        (integrable_fill hA hR i a (fun x => c i x * c j x)).aestronglyMeasurable
        (c := ∑ x, |c i x * c j x|) (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs]
          exact single_le_sum (f := fun x => |c i x * c j x|) (fun x _ => abs_nonneg _)
            (mem_univ _)))
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [hfill]
    ring
  · intro h; exact absurd (mem_univ i) h

omit [DecidableEq α] in
-- The expectation of a function of the action of index `i`.
private theorem integral_comp_action (hA : ∀ i, Measurable (A i)) {πD : α → ℝ}
    (hlaw : ∀ i a, μ.real {ω | A i ω = a} = πD a) (i : Fin n) (f : α → ℝ) :
    ∫ ω, f (A i ω) ∂μ = ∑ a, πD a * f a := by
  classical
  have hpt : ∀ ω, f (A i ω) = ∑ a, f a * (if A i ω = a then 1 else 0) := fun ω => by
    rw [sum_eq_single (A i ω)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp_rw [hpt]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, integral_ite_eq hA, hlaw, mul_comm]
  · exact fun a _ => integrable_comp_actions hA (fun x => f a * (if x i = a then 1 else 0))

/-- **The errors of importance weighting and of the regression estimator are computed exactly.** Let
$\mathcal A$ be a finite set of $K$ actions, let $\pi_D(a) > 0$, and let $\pi(a)$, $r(a)$ and
$\sigma^2(a)$ be real numbers for each action $a$. On a probability space, let
$(A_1, R_1), \dots, (A_n, R_n)$ be independent pairs of an action and a square-integrable real
reward such that, for every $i$ and every action $a$, $P(A_i = a) = \pi_D(a)$,
$\mathbb E[R_i \mathbf 1\{A_i = a\}] = \pi_D(a) r(a)$ and
$\mathbb E[(R_i - r(a))^2 \mathbf 1\{A_i = a\}] = \pi_D(a) \sigma^2(a)$: given $A_i = a$, the reward
has mean $r(a)$ and variance $\sigma^2(a)$. Let $v = \sum_a \pi(a) r(a)$, let $N(a)$ be the number
of indices $i$ with $A_i = a$, and let
$$V_1 = \sum_a \frac{\pi(a)^2 \sigma^2(a)}{\pi_D(a)}, \qquad V_2 = \sum_a \frac{\pi(a)^2
  r(a)^2}{\pi_D(a)} - v^2.$$
The importance weighting estimate is
$\hat v_{\mathrm{IW}} = \frac1n \sum_i \pi(A_i) R_i / \pi_D(A_i)$. The regression estimate is
$\hat v_{\mathrm{R}} = \sum_a \pi(a) \hat r(a)$, where $\hat r(a)$ is the mean of the rewards $R_i$
with $A_i = a$, and $0$ if $N(a) = 0$.

1. If $n \ge 1$, then $\mathbb E\, \hat v_{\mathrm{IW}} = v$ and
   $\mathbb E (\hat v_{\mathrm{IW}} - v)^2 = (V_1 + V_2) / n$.
2. The regression estimate has the error
   $\mathbb E (\hat v_{\mathrm R} - v)^2 = \sum_a \pi(a)^2 \sigma^2(a)\,
   \mathbb E\bigl[\mathbf 1\{N(a) > 0\} / N(a)\bigr] +
   \mathbb E\bigl(\sum_a \pi(a) r(a) \mathbf 1\{N(a) = 0\}\bigr)^2$.
3. If $n \ge 1$ and $|r(a)| \le B$ for every action $a$, then
   $\mathbb E (\hat v_{\mathrm R} - v)^2 \le 2 V_1 / (n + 1) +
   K B^2 \sum_a \pi(a)^2 (1 - \pi_D(a))^n$.

Source: [L. Li, R. Munos and Cs. Szepesvári, *Toward Minimax Off-policy Value Estimation*,
Proceedings of the 18th International Conference on Artificial Intelligence and Statistics, PMLR 38,
608–616, 2015][li2015toward] (read: Sections 1 and 2 and the supplementary Appendices A.4, A.6 and
A.7). Item 1 is its Proposition 1, proved in Appendix A.4 by the law of total variance. Item 2 is
equivalent to the decomposition into variance and squared bias in the proof of its Proposition 2
(Appendix A.6), obtained there by conditioning on the counts, before the term without noise is
bounded by its Lemma 2. Item 3 follows the proof of its Theorem 3 (Appendix A.7): for nonnegative
rewards, its second term is the bound (14) there with $r(a)^2 \le B^2$, and its Lemma 1 gives there
$n\, \mathbb E[\mathbf 1\{N(a) > 0\} / N(a)] \le 5 / \pi_D(a)$. Derived here: the bound
$\mathbb E[\mathbf 1\{N(a) > 0\} / N(a)] \le 2 / ((n + 1) \pi_D(a))$, which gives the first term
$2 V_1 / (n + 1)$ of item 3, rewards and weights $\pi(a)$ of any sign, and the proofs, which use no
conditional laws. -/
theorem error_importanceWeighting_regression {πD π r σ2 : α → ℝ} (hπD : ∀ a, 0 < πD a)
    (hA : ∀ i, Measurable (A i)) (hR : ∀ i, Measurable (R i))
    (hind : iIndepFun (fun i ω => (A i ω, R i ω)) μ)
    (hlaw : ∀ i a, μ.real {ω | A i ω = a} = πD a) (hL2 : ∀ i, MemLp (R i) 2 μ)
    (hmean : ∀ i a, ∫ ω, R i ω * (if A i ω = a then 1 else 0) ∂μ = πD a * r a)
    (hvar : ∀ i a, ∫ ω, (R i ω - r a) ^ 2 * (if A i ω = a then 1 else 0) ∂μ = πD a * σ2 a) :
    (0 < n →
      ∫ ω, importanceWeighting πD π (fun i => A i ω) (fun i => R i ω) ∂μ = ∑ a, π a * r a ∧
      ∫ ω, (importanceWeighting πD π (fun i => A i ω) (fun i => R i ω) -
          ∑ a, π a * r a) ^ 2 ∂μ =
        (∑ a, π a ^ 2 * σ2 a / πD a +
          (∑ a, π a ^ 2 * r a ^ 2 / πD a - (∑ a, π a * r a) ^ 2)) / n) ∧
    ∫ ω, (regression π (fun i => A i ω) (fun i => R i ω) - ∑ a, π a * r a) ^ 2 ∂μ =
      ∑ a, π a ^ 2 * σ2 a * ∫ ω, ((count (fun i => A i ω) a : ℝ))⁻¹ ∂μ +
        ∫ ω, (∑ a, π a * r a * (if count (fun i => A i ω) a = 0 then 1 else 0)) ^ 2 ∂μ ∧
    (0 < n → ∀ B, (∀ a, |r a| ≤ B) →
      ∫ ω, (regression π (fun i => A i ω) (fun i => R i ω) - ∑ a, π a * r a) ^ 2 ∂μ ≤
        2 * (∑ a, π a ^ 2 * σ2 a / πD a) / (n + 1) +
          Fintype.card α * B ^ 2 * ∑ a, π a ^ 2 * (1 - πD a) ^ n) := by
  have hAind : iIndepFun A μ := hind.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  set v := ∑ a, π a * r a with hv
  have hbound : ∀ (h : (Fin n → α) → ℝ) ω, ‖h (fun j => A j ω)‖ ≤ ∑ x, |h x| := fun h ω => by
    rw [Real.norm_eq_abs]
    exact single_le_sum (f := fun x => |h x|) (fun x _ => abs_nonneg _) (mem_univ _)
  have hmemc : ∀ h : (Fin n → α) → ℝ, MemLp (fun ω => h (fun j => A j ω)) ⊤ μ := fun h =>
    MemLp.of_bound (integrable_comp_actions hA h).aestronglyMeasurable _
      (ae_of_all _ (hbound h))
  have hXmem : ∀ c : Fin n → (Fin n → α) → ℝ,
      MemLp (fun ω => ∑ i, (R i ω - r (A i ω)) * c i (fun j => A j ω)) 2 μ := fun c =>
    memLp_finsetSum _ fun i _ => (memLp_noise hA hL2 r i).fun_mul (hmemc (c i))
  -- The second moment of a weighted noise plus a function of the actions.
  have hsq : ∀ (c : Fin n → (Fin n → α) → ℝ) (Y : (Fin n → α) → ℝ),
      ∫ ω, (∑ i, (R i ω - r (A i ω)) * c i (fun j => A j ω) + Y (fun j => A j ω)) ^ 2 ∂μ =
        ∫ ω, ∑ i, σ2 (A i ω) * c i (fun j => A j ω) ^ 2 ∂μ +
          ∫ ω, Y (fun j => A j ω) ^ 2 ∂μ := by
    intro c Y
    have hXY := integral_sum_noise_mul hA hR hind hL2 hlaw hmean (fun i x => c i x * Y x)
    have hX2 := integral_sum_noise_sq hA hR hind hL2 hlaw hmean hvar c
    have hpt : ∀ ω, (∑ i, (R i ω - r (A i ω)) * c i (fun j => A j ω) + Y (fun j => A j ω)) ^ 2 =
        (∑ i, (R i ω - r (A i ω)) * c i (fun j => A j ω)) ^ 2 +
          (2 * ∑ i, (R i ω - r (A i ω)) * (c i (fun j => A j ω) * Y (fun j => A j ω)) +
            Y (fun j => A j ω) ^ 2) := fun ω => by
      have : ∑ i, (R i ω - r (A i ω)) * (c i (fun j => A j ω) * Y (fun j => A j ω)) =
          (∑ i, (R i ω - r (A i ω)) * c i (fun j => A j ω)) * Y (fun j => A j ω) := by
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by ring
      rw [this]
      ring
    simp_rw [hpt]
    rw [integral_add (hXmem c).integrable_sq, integral_add, integral_const_mul, hXY, hX2]
    · ring
    · exact ((hXmem fun i x => c i x * Y x).integrable one_le_two).const_mul 2
    · exact integrable_comp_actions hA (fun x => Y x ^ 2)
    · exact (((hXmem fun i x => c i x * Y x).integrable one_le_two).const_mul 2).add
        (integrable_comp_actions hA (fun x => Y x ^ 2))
  -- Item 2.
  set c : Fin n → (Fin n → α) → ℝ := fun i x => π (x i) / count x (x i)
  set Y : (Fin n → α) → ℝ := fun x => ∑ a, π a * r a * (if count x a = 0 then 1 else 0)
  have hreg : ∀ ω, regression π (fun i => A i ω) (fun i => R i ω) - v =
      ∑ i, (R i ω - r (A i ω)) * c i (fun j => A j ω) + (fun x => -Y x) (fun j => A j ω) :=
    fun ω => by
      rw [hv, regression_sub]
      simp only [c, Y, sub_eq_add_neg]
      congr 1
      exact sum_congr rfl fun i _ => by ring
  have hitem2 : ∫ ω, (regression π (fun i => A i ω) (fun i => R i ω) - v) ^ 2 ∂μ =
      ∑ a, π a ^ 2 * σ2 a * ∫ ω, ((count (fun i => A i ω) a : ℝ))⁻¹ ∂μ +
        ∫ ω, Y (fun j => A j ω) ^ 2 ∂μ := by
    simp_rw [hreg]
    rw [hsq c (fun x => -Y x)]
    simp only [neg_sq]
    congr 1
    have hpt : ∀ ω, ∑ i, σ2 (A i ω) * c i (fun j => A j ω) ^ 2 =
        ∑ a, π a ^ 2 * σ2 a * ((count (fun i => A i ω) a : ℝ))⁻¹ := fun ω => by
      rw [sum_sq_div_count π σ2 (fun j => A j ω)]
      exact sum_congr rfl fun a _ => by rw [div_eq_mul_inv]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun a _ => integrable_comp_actions hA
      (fun x => π a ^ 2 * σ2 a * ((count x a : ℝ))⁻¹)]
    exact sum_congr rfl fun a _ => integral_const_mul _ _
  refine ⟨fun hn => ?_, hitem2, fun hn B hB => ?_⟩
  · -- Item 1.
    have h1 : ∑ a, πD a = 1 := by
      have := integral_comp_action (μ := μ) hA hlaw ⟨0, hn⟩ (fun _ => (1 : ℝ))
      simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
      linarith
    set u : α → ℝ := fun a => π a * r a / πD a - v
    set c' : Fin n → (Fin n → α) → ℝ := fun i x => π (x i) / πD (x i)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hIW : ∀ ω, importanceWeighting πD π (fun i => A i ω) (fun i => R i ω) - v =
        (∑ i, (R i ω - r (A i ω)) * c' i (fun j => A j ω) +
          (fun x => ∑ i, u (x i)) (fun j => A j ω)) / n := fun ω => by
      simp only [importanceWeighting, c', u]
      rw [eq_div_iff hn', sub_mul, div_mul_cancel₀ _ hn', ← sum_add_distrib]
      have : v * n = ∑ _i : Fin n, v := by simp [mul_comm]
      rw [this, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      field_simp [(hπD (A i ω)).ne']
      ring
    have hu0 : ∀ i, ∫ ω, u (A i ω) ∂μ = 0 := fun i => by
      rw [integral_comp_action hA hlaw i u]
      simp only [u, mul_sub]
      rw [sum_sub_distrib, ← sum_mul, h1, one_mul]
      have : ∀ a, πD a * (π a * r a / πD a) = π a * r a := fun a => by
        field_simp [(hπD a).ne']
      simp only [this, ← hv, sub_self]
    have hU2 : ∫ ω, (∑ i, u (A i ω)) ^ 2 ∂μ =
        n * (∑ a, π a ^ 2 * r a ^ 2 / πD a - v ^ 2) := by
      have hpt : ∀ ω, (∑ i, u (A i ω)) ^ 2 = ∑ i, ∑ j, u (A i ω) * u (A j ω) := fun ω => by
        rw [sq, sum_mul_sum]
      simp_rw [hpt]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_comp_actions hA (fun x => u (x i) * u (x j))]
      have hdiag : ∀ i, ∫ ω, ∑ j, u (A i ω) * u (A j ω) ∂μ =
          ∑ a, π a ^ 2 * r a ^ 2 / πD a - v ^ 2 := fun i => by
        rw [integral_finsetSum _ fun j _ => integrable_comp_actions hA
          (fun x => u (x i) * u (x j)), sum_eq_single i]
        · rw [integral_comp_action hA hlaw i (fun a => u a * u a)]
          simp only [u]
          have : ∀ a, πD a * ((π a * r a / πD a - v) * (π a * r a / πD a - v)) =
              π a ^ 2 * r a ^ 2 / πD a - 2 * v * (π a * r a) + v ^ 2 * πD a := fun a => by
            field_simp [(hπD a).ne']
            ring
          simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, ← hv]
          ring
        · intro j _ hji
          have hij : IndepFun (fun ω => u (A i ω)) (fun ω => u (A j ω)) μ :=
            (hAind.indepFun (Ne.symm hji)).comp (measurable_of_countable u)
              (measurable_of_countable u)
          rw [hij.integral_fun_mul_eq_mul_integral
            (integrable_comp_actions hA (fun x => u (x i))).aestronglyMeasurable
            (integrable_comp_actions hA (fun x => u (x j))).aestronglyMeasurable]
          simp only [hu0, mul_zero]
        · intro h; exact absurd (mem_univ i) h
      simp only [hdiag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hX2 : ∫ ω, ∑ i, σ2 (A i ω) * c' i (fun j => A j ω) ^ 2 ∂μ =
        n * ∑ a, π a ^ 2 * σ2 a / πD a := by
      rw [integral_finsetSum _ fun i _ => integrable_comp_actions hA
        (fun x => σ2 (x i) * c' i x ^ 2)]
      have : ∀ i, ∫ ω, σ2 (A i ω) * c' i (fun j => A j ω) ^ 2 ∂μ =
          ∑ a, π a ^ 2 * σ2 a / πD a := fun i => by
        rw [integral_comp_action hA hlaw i (fun a => σ2 a * (π a / πD a) ^ 2)]
        exact sum_congr rfl fun a _ => by field_simp [(hπD a).ne']
      simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hXmean := integral_sum_noise_mul hA hR hind hL2 hlaw hmean c'
    constructor
    · have hpt : ∀ ω, importanceWeighting πD π (fun i => A i ω) (fun i => R i ω) =
          (∑ i, (R i ω - r (A i ω)) * c' i (fun j => A j ω)) / n +
            (∑ i, u (A i ω)) / n + v := fun ω => by
        have := hIW ω
        rw [add_div] at this
        linarith
      simp_rw [hpt]
      rw [integral_add, integral_add, integral_div, integral_div, hXmean,
        integral_finsetSum _ fun i _ => integrable_comp_actions hA (fun x => u (x i))]
      · simp [hu0]
      · exact ((hXmem c').integrable one_le_two).div_const _
      · exact (integrable_finsetSum _ fun i _ =>
          integrable_comp_actions hA (fun x => u (x i))).div_const _
      · exact (((hXmem c').integrable one_le_two).div_const _).add
          ((integrable_finsetSum _ fun i _ =>
            integrable_comp_actions hA (fun x => u (x i))).div_const _)
      · exact integrable_const _
    · simp_rw [hIW, div_pow]
      rw [integral_div, hsq c' (fun x => ∑ i, u (x i)), hX2, hU2]
      field_simp
  · -- Item 3.
    have h1 : ∑ a, πD a = 1 := by
      have := integral_comp_action (μ := μ) hA hlaw ⟨0, hn⟩ (fun _ => (1 : ℝ))
      simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
      linarith
    have hσ : ∀ a, 0 ≤ σ2 a := fun a => by
      have h := hvar ⟨0, hn⟩ a
      have hnn : 0 ≤ ∫ ω, (R ⟨0, hn⟩ ω - r a) ^ 2 *
          (if A ⟨0, hn⟩ ω = a then 1 else 0) ∂μ :=
        integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)
      rw [h] at hnn
      exact nonneg_of_mul_nonneg_right (by linarith) (hπD a)
    have hw : ∀ x : Fin n → α, 0 ≤ ∏ i, πD (x i) := fun x =>
      prod_nonneg fun i _ => (hπD _).le
    rw [hitem2]
    gcongr ?_ + ?_
    · -- The noise term.
      rw [mul_sum, sum_div]
      refine sum_le_sum fun a _ => ?_
      rw [integral_comp_actions hA hAind hlaw (fun x => ((count x a : ℝ))⁻¹)]
      have hinv : ∑ x : Fin n → α, (∏ i, πD (x i)) * ((count x a : ℝ))⁻¹ ≤
          2 * (1 / ((n + 1) * πD a)) := by
        calc ∑ x : Fin n → α, (∏ i, πD (x i)) * ((count x a : ℝ))⁻¹
            ≤ ∑ x : Fin n → α, 2 * ((∏ i, πD (x i)) / ((count x a : ℝ) + 1)) :=
              sum_le_sum fun x _ => by
                rw [mul_div_assoc', le_div_iff₀ (by positivity)]
                rcases Nat.eq_zero_or_pos (count x a) with h0 | hpos
                · simp only [h0, Nat.cast_zero, inv_zero, mul_zero, zero_mul]
                  exact mul_nonneg zero_le_two (hw x)
                · have hc : (1 : ℝ) ≤ count x a := by exact_mod_cast hpos
                  have hc0 : (0 : ℝ) < count x a := by linarith
                  rw [mul_assoc, inv_mul_eq_div, mul_div_assoc', div_le_iff₀ hc0]
                  nlinarith [hw x]
          _ = 2 * ∑ x : Fin n → α, (∏ i, πD (x i)) / ((count x a : ℝ) + 1) := by
              rw [mul_sum]
          _ ≤ 2 * (1 / ((n + 1) * πD a)) := by
              gcongr
              exact sum_prod_div_count_succ_le (fun b => (hπD b).le) h1 (hπD a)
      have hσa : 0 ≤ π a ^ 2 * σ2 a := mul_nonneg (sq_nonneg _) (hσ a)
      calc π a ^ 2 * σ2 a * ∑ x : Fin n → α, (∏ i, πD (x i)) * ((count x a : ℝ))⁻¹
          ≤ π a ^ 2 * σ2 a * (2 * (1 / ((n + 1) * πD a))) :=
            mul_le_mul_of_nonneg_left hinv hσa
        _ = 2 * (π a ^ 2 * σ2 a / πD a) / (n + 1) := by
            field_simp [(hπD a).ne']
    · -- The bias term.
      rw [integral_comp_actions hA hAind hlaw (fun x => Y x ^ 2)]
      calc ∑ x : Fin n → α, (∏ i, πD (x i)) * Y x ^ 2
          ≤ ∑ x : Fin n → α, (∏ i, πD (x i)) * ((Fintype.card α * B ^ 2) *
              ∑ a, π a ^ 2 * (if count x a = 0 then 1 else 0)) := sum_le_sum fun x _ => by
            refine mul_le_mul_of_nonneg_left ?_ (hw x)
            calc Y x ^ 2 ≤ (univ.card : ℝ) *
                  ∑ a, (π a * r a * (if count x a = 0 then 1 else 0)) ^ 2 :=
                  sq_sum_le_card_mul_sum_sq
              _ ≤ (univ.card : ℝ) * ∑ a, B ^ 2 * (π a ^ 2 * (if count x a = 0 then 1 else 0)) := by
                  gcongr with a
                  have hr2 : r a ^ 2 ≤ B ^ 2 := by
                    have := hB a
                    nlinarith [abs_nonneg (r a), sq_abs (r a)]
                  split_ifs
                  · nlinarith [sq_nonneg (π a)]
                  · simp
              _ = (Fintype.card α * B ^ 2) * ∑ a, π a ^ 2 * (if count x a = 0 then 1 else 0) := by
                  rw [card_univ, ← mul_sum]
                  ring
        _ = Fintype.card α * B ^ 2 * ∑ a, π a ^ 2 * (1 - πD a) ^ n :=
            sum_weight_mul_sum h1 π _

end Probability

end Cslib.MachineLearning.Bandit.OffPolicyEvaluation
