/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Which of two models is better depends on the number of attempts

Two models are compared by the share of problems they solve. One leaderboard counts one attempt,
another counts a problem as solved when one of $100$ attempts is right. Can the two leaderboards
give different orders, how often can the order change with the number $k$ of attempts, and which
model wins for large $k$?

A model has a failure number $a(x) \ge 0$ on each problem $x$ of a finite set, and the problems have
weights $\omega(x) \ge 0$. When $a(x) \le 1$ is the probability that one attempt fails and the
attempts are independent, the sum $A(k) = \sum_x \omega(x) a(x)^k$ is the expected weight left
unsolved after $k$ attempts, an expected share when the weights have total $1$; for other numbers
the theorems compare sums of powers. A model wins here when its sum is smaller, which need not show
on every observed leaderboard. We count changes of strict order for positive integers $k$, omitting
ties.

* `unsolved`: the sum $A(k) = \sum_x \omega(x) a(x)^k$.
* `levelWeight`: the weight $W_a(q)$ of the problems with $a(x) = q$.
* `hardest_level_decides`: for nonnegative weights and failure numbers, if two models give the same
  weight to every level above $q > 0$ and the first gives less weight to $q$, the first has the
  smaller sum for every large $k$, with an explicit threshold.
* `steady_against_uneven`: for weights of total $1$, a model with the same failure number $c \ge 0$
  on every problem (a probability when $c \le 1$) against a model with failure numbers $b \ge 0$, of
  weighted mean $m$ and largest value $M$ on the problems of positive weight: the first never has
  the larger sum if $c \le m$, never the smaller if $c \ge M$, and for $m < c < M$ the strict order
  is reversed exactly once, possibly with a tie in between.
* `order_changes_twice`: two models on five problems of equal weight whose strict order is reversed
  twice.

**Reading.** A model that solves half of the problems for certain and never the others, against a
model that solves every problem with probability $1/3$, has the expected solved share $1/2$ against
$1/3$ at one attempt, $1/2$ against $5/9$ at two and $1/2$ against about $0.98$ at ten. So choose
the model by the number of attempts that will be used: the order after one attempt need not be the
order after a hundred. For many attempts the largest positive level $q$ at which the weights
$W_a(q)$ and $W_b(q)$ differ decides the strict order; if there is no such level, the two sums are
equal for every $k$.

Nothing is claimed for attempts that depend on each other, a verifier that makes mistakes, the
estimation of the probabilities or the cost of attempts, and no general bound on the number of
reversals is formalized here.

## References

* Sanja Kovač and Josip Pečarić, *Power Sum Inequalities for Monotone Sequences with Applications
  to Fibonacci Numbers*, INTEGERS 26 (2026), Article A101 (not read; unverified).
* M. Chen et al., *Evaluating large language models trained on code* (not read; unverified), for
  counting a problem as solved when one of $k$ attempts is right.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.OrderByAttempts

open Finset

/-- **Weight left unsolved after $k$ attempts.** For a finite set $X$ of problems with weights
$\omega(x)$ and numbers $a(x)$, the sum $A(k) = \sum_x \omega(x) a(x)^k$, with $0^0 = 1$. When
$a(x) \in [0, 1]$ is the probability that one attempt fails on the problem $x$ and the attempts are
independent, $a(x)^k$ is the probability that $k$ attempts all fail on $x$; with weights
$\omega \ge 0$ of total $1$, $A(k)$ is then the mean share of problems left unsolved.

Source: introduced here. -/
def unsolved {X : Type*} [Fintype X] (ω a : X → ℝ) (k : ℕ) : ℝ := ∑ x, ω x * a x ^ k

/-- **Weight of a failure level.** For a finite set $X$ of problems with weights $\omega(x)$,
numbers $a(x)$ and a real number $q$, the weight $W_a(q) = \sum_{x : a(x) = q} \omega(x)$ of the
problems with $a(x) = q$.

Source: introduced here. -/
noncomputable def levelWeight {X : Type*} [Fintype X] (ω a : X → ℝ) (q : ℝ) : ℝ :=
  ∑ x, if a x = q then ω x else 0

/-! ### The hardest level decides -/

-- The part of the sum above a level, grouped by levels.
private theorem sum_above_eq {X : Type*} [Fintype X] (ω a : X → ℝ) (q : ℝ) (k : ℕ)
    (L : Finset ℝ) (hL : ∀ x, a x ∈ L) :
    ∑ x, (if q < a x then ω x * a x ^ k else 0) =
      ∑ q' ∈ L, if q < q' then levelWeight ω a q' * q' ^ k else 0 := by
  classical
  simp only [levelWeight]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := L) (g := a) (fun x _ => hL x)]
  refine Finset.sum_congr rfl fun q' _ => ?_
  split_ifs with hq
  · rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h1 h2 <;> simp_all
  · refine Finset.sum_eq_zero fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2]
    simp [hq]

/-- **For nonnegative weights and nonnegative failure numbers $a$ and $b$ of two models, if every
level above $q > 0$ has the same weight for both models and the level $q$ has less weight for the
first, then the first model has the smaller sum $\sum_x \omega(x) a(x)^k$ for every large $k$, and
already for every $k$ with $\Omega r^k < (W_b(q) - W_a(q)) q^k$, where $r \ge 0$ is at least every
level of the first model below $q$ and $\Omega$ is the total weight.** Let $X$ be a finite set of
problems with weights $\omega(x) \ge 0$. For numbers $a(x) \ge 0$, write
$A(k) = \sum_x \omega(x) a(x)^k$, with $0^0 = 1$; when $a(x) \le 1$ is the probability that one
attempt fails on $x$ and the attempts are independent, $A(k)$ is the expected weight of the problems
left unsolved after $k$ attempts, an expected share when the weights have total $1$. For a real
number $q'$ let $W_a(q') = \sum_{x : a(x) = q'} \omega(x)$, and define $B(k)$ and $W_b$ in the same
way from numbers $b(x) \ge 0$. Let $q > 0$ with $W_a(q') = W_b(q')$ for every $q' > q$ and
$W_a(q) < W_b(q)$, and let $\Omega = \sum_x \omega(x)$.
Then:

1. for every $r \ge 0$ with $a(x) \le r$ whenever $a(x) < q$, and every $k$ with
   $\Omega r^k < (W_b(q) - W_a(q)) q^k$, $A(k) < B(k)$;
2. there is $K$ with $A(k) < B(k)$ for every $k \ge K$.

Source: derived here. -/
theorem hardest_level_decides {X : Type*} [Fintype X] {ω a b : X → ℝ} (hω : ∀ x, 0 ≤ ω x)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) {q : ℝ} (hq : 0 < q)
    (habove : ∀ q', q < q' → levelWeight ω a q' = levelWeight ω b q')
    (hlt : levelWeight ω a q < levelWeight ω b q) :
    (∀ (r : ℝ) (k : ℕ), 0 ≤ r → (∀ x, a x < q → a x ≤ r) →
        (∑ x, ω x) * r ^ k < (levelWeight ω b q - levelWeight ω a q) * q ^ k →
        unsolved ω a k < unsolved ω b k) ∧
      ∃ K, ∀ k, K ≤ k → unsolved ω a k < unsolved ω b k := by
  classical
  set L : Finset ℝ := univ.image a ∪ univ.image b with hLdef
  have hLa : ∀ x, a x ∈ L := fun x => mem_union_left _ (mem_image_of_mem a (mem_univ x))
  have hLb : ∀ x, b x ∈ L := fun x => mem_union_right _ (mem_image_of_mem b (mem_univ x))
  -- split each sum into the parts above, at and below the level `q`
  have hsplit : ∀ (c : X → ℝ) (k : ℕ), unsolved ω c k =
      ∑ x, (if q < c x then ω x * c x ^ k else 0) + levelWeight ω c q * q ^ k +
        ∑ x, (if c x < q then ω x * c x ^ k else 0) := by
    intro c k
    simp only [unsolved, levelWeight, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases lt_trichotomy (c x) q with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have habove_eq : ∀ k, ∑ x, (if q < a x then ω x * a x ^ k else 0) =
      ∑ x, (if q < b x then ω x * b x ^ k else 0) := by
    intro k
    rw [sum_above_eq ω a q k L hLa, sum_above_eq ω b q k L hLb]
    refine Finset.sum_congr rfl fun q' _ => ?_
    split_ifs with h
    · rw [habove q' h]
    · rfl
  have hbelow_nonneg : ∀ k, 0 ≤ ∑ x, (if b x < q then ω x * b x ^ k else 0) := fun k =>
    Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact mul_nonneg (hω x) (pow_nonneg (hb x) k)
      · exact le_rfl
  have hexplicit : ∀ (r : ℝ) (k : ℕ), 0 ≤ r → (∀ x, a x < q → a x ≤ r) →
      (∑ x, ω x) * r ^ k < (levelWeight ω b q - levelWeight ω a q) * q ^ k →
      unsolved ω a k < unsolved ω b k := by
    intro r k hr hbelow hcmp
    have hA : ∑ x, (if a x < q then ω x * a x ^ k else 0) ≤ (∑ x, ω x) * r ^ k := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha x) (hbelow x h) k) (hω x)
      · exact mul_nonneg (hω x) (pow_nonneg hr k)
    rw [hsplit a k, hsplit b k, habove_eq k]
    nlinarith [hbelow_nonneg k]
  refine ⟨hexplicit, ?_⟩
  -- a level `r < q` above every level below `q`
  obtain ⟨r, hr0, hrq, hr⟩ : ∃ r, 0 ≤ r ∧ r < q ∧ ∀ x, a x < q → a x ≤ r := by
    by_cases hS : (univ.filter fun x => a x < q).Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image _ a hS
      refine ⟨a x₀, ha x₀, (mem_filter.1 hx₀).2, fun x hx => hmax x (mem_filter.2 ⟨mem_univ x, hx⟩)⟩
    · refine ⟨0, le_rfl, hq, fun x hx => absurd ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩⟩ hS⟩
  set Δ := levelWeight ω b q - levelWeight ω a q with hΔ
  have hΔ0 : 0 < Δ := by rw [hΔ]; linarith
  set Ω := ∑ x, ω x with hΩ
  have hΩ0 : 0 ≤ Ω := Finset.sum_nonneg fun x _ => hω x
  have hρ0 : 0 ≤ r / q := div_nonneg hr0 hq.le
  have hρ1 : r / q < 1 := (div_lt_one hq).2 hrq
  obtain ⟨K, hK⟩ : ∃ K : ℕ, Ω * (r / q) ^ K < Δ := by
    rcases hΩ0.eq_or_lt with h | h
    · exact ⟨0, by rw [← h]; simpa using hΔ0⟩
    · obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hΔ0 h) hρ1
      exact ⟨K, by rw [lt_div_iff₀ h] at hK; linarith⟩
  refine ⟨K, fun k hk => hexplicit r k hr0 hr ?_⟩
  have hqk : 0 < q ^ k := pow_pos hq k
  have hpow : (r / q) ^ k ≤ (r / q) ^ K := pow_le_pow_of_le_one hρ0 hρ1.le hk
  have hrk : r ^ k = (r / q) ^ k * q ^ k := by rw [div_pow, div_mul_cancel₀ _ hqk.ne']
  rw [hrk]
  calc Ω * ((r / q) ^ k * q ^ k) ≤ Ω * ((r / q) ^ K * q ^ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hqk.le) hΩ0
    _ = (Ω * (r / q) ^ K) * q ^ k := by ring
    _ < Δ * q ^ k := mul_lt_mul_of_pos_right hK hqk

/-! ### A steady model against an uneven one -/

-- The unsolved sums are log-convex in the number of attempts.
private theorem unsolved_sq_le {X : Type*} [Fintype X] {ω b : X → ℝ} (hω : ∀ x, 0 ≤ ω x)
    (hb : ∀ x, 0 ≤ b x) (k : ℕ) :
    unsolved ω b (k + 1) ^ 2 ≤ unsolved ω b k * unsolved ω b (k + 2) := by
  simp only [unsolved]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun x _ => mul_nonneg (hω x) (pow_nonneg (hb x) _))
    (fun x _ => mul_nonneg (hω x) (pow_nonneg (hb x) _)) fun x _ => le_of_eq ?_
  ring

/-- **For weights of total $1$, a model with the same failure number $c \ge 0$ on every problem and
a model with failure numbers $b \ge 0$, of weighted mean $m$ and of largest value $M$ on the
problems of positive weight: if $c \le m$ the first never has the larger sum of $k$-th powers, if
$c \ge M$ it never has the smaller one, and if $m < c < M$ the second has the smaller sum for
$1 \le k < K$ and the larger one for every $k > K$, for some $K \ge 2$.** Let $X$ be a finite set of
problems with weights $\omega(x) \ge 0$. For numbers $a(x) \ge 0$, write
$A(k) = \sum_x \omega(x) a(x)^k$, with $0^0 = 1$; when $a(x) \le 1$ is the probability that one
attempt fails on $x$ and the attempts are independent, $A(k)$ is the expected weight of the problems
left unsolved after $k$ attempts, an expected share when the weights have total $1$. Let the weights
have total $1$, let $b(x) \ge 0$, $B(k) = \sum_x \omega(x) b(x)^k$ and $m = \sum_x \omega(x) b(x)$,
and let $c \ge 0$; for $c \le 1$, a model that fails every problem with probability $c$ leaves the
expected share $c^k$ unsolved after $k$ attempts. Then:

1. if $c \le m$, then $c^k \le B(k)$ for every $k$;
2. if $b(x) \le c$ whenever $\omega(x) > 0$, then $B(k) \le c^k$ for every $k$;
3. if $m < c$ and $c < b(x)$ for some $x$ with $\omega(x) > 0$, then there is $K \ge 2$ with
   $B(k) < c^k$ for $1 \le k < K$, $c^K \le B(K)$, and $c^k < B(k)$ for every $k > K$.

So in case 3 the strict order is reversed exactly once, possibly with a tie at $K$.

Source: derived here, except that for $k \ge 2$, $c = m$, positive numbers $b(x)$ and positive
weights, item 1 is the case $\alpha = 1$, $\beta = k$ of Sanja Kovač and Josip Pečarić, *Power Sum
Inequalities for Monotone Sequences with Applications to Fibonacci Numbers*, INTEGERS 26 (2026),
Article A101, Theorem 4(ii), stated there for positive terms, positive weights, $0 < \alpha < \beta$
and a monotone sequence (not read; unverified); the case $c < m$ follows from $c^k \le m^k$, and
$k = 0, 1$ are elementary. Background: M. Chen et al., *Evaluating large language models trained on
code* (not read; unverified). -/
theorem steady_against_uneven {X : Type*} [Fintype X] {ω b : X → ℝ} (hω : ∀ x, 0 ≤ ω x)
    (hsum : ∑ x, ω x = 1) (hb : ∀ x, 0 ≤ b x) {c : ℝ} (hc : 0 ≤ c) :
    (c ≤ ∑ x, ω x * b x → ∀ k, c ^ k ≤ unsolved ω b k) ∧
      ((∀ x, 0 < ω x → b x ≤ c) → ∀ k, unsolved ω b k ≤ c ^ k) ∧
      (∑ x, ω x * b x < c → (∃ x, 0 < ω x ∧ c < b x) →
        ∃ K, 2 ≤ K ∧ (∀ k, 1 ≤ k → k < K → unsolved ω b k < c ^ k) ∧
          c ^ K ≤ unsolved ω b K ∧ ∀ k, K < k → c ^ k < unsolved ω b k) := by
  classical
  have hzero : unsolved ω b 0 = 1 := by simp [unsolved, hsum]
  have hone : unsolved ω b 1 = ∑ x, ω x * b x := by simp [unsolved]
  refine ⟨fun hcm k => ?_, fun hM k => ?_, fun hmc ⟨x₀, hx₀, hcx₀⟩ => ?_⟩
  · -- Jensen's inequality for the power `k`
    have := Real.pow_arith_mean_le_arith_mean_pow univ ω b (fun x _ => hω x) hsum
      (fun x _ => hb x) k
    exact (pow_le_pow_left₀ hc hcm k).trans this
  · simp only [unsolved]
    calc ∑ x, ω x * b x ^ k ≤ ∑ x, ω x * c ^ k := by
          refine Finset.sum_le_sum fun x _ => ?_
          rcases (hω x).eq_or_lt with h | h
          · rw [← h]; simp
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb x) (hM x h) k) (hω x)
      _ = c ^ k := by rw [← Finset.sum_mul, hsum, one_mul]
  · -- the uneven model wins at first and loses for many attempts
    have hm0 : 0 ≤ ∑ x, ω x * b x := Finset.sum_nonneg fun x _ => mul_nonneg (hω x) (hb x)
    have hc0 : 0 < c := lt_of_le_of_lt hm0 hmc
    have hb₀ : 0 < b x₀ := hc0.trans hcx₀
    have hpos : ∀ k, 0 < unsolved ω b k := fun k => by
      simp only [unsolved]
      exact lt_of_lt_of_le (mul_pos hx₀ (pow_pos hb₀ k))
        (Finset.single_le_sum (f := fun x => ω x * b x ^ k)
          (fun x _ => mul_nonneg (hω x) (pow_nonneg (hb x) k)) (mem_univ x₀))
    have hex : ∃ k, 1 ≤ k ∧ c ^ k ≤ unsolved ω b k := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hx₀ ((div_lt_one hb₀).2 hcx₀)
      refine ⟨k + 1, by omega, ?_⟩
      have h1 : c ^ (k + 1) ≤ ω x₀ * b x₀ ^ (k + 1) := by
        rw [div_pow] at hk
        have hbk : 0 < b x₀ ^ k := pow_pos hb₀ k
        rw [div_lt_iff₀ hbk] at hk
        rw [pow_succ, pow_succ]
        nlinarith [pow_nonneg hc k]
      exact h1.trans (Finset.single_le_sum (f := fun x => ω x * b x ^ (k + 1))
        (fun x _ => mul_nonneg (hω x) (pow_nonneg (hb x) _)) (mem_univ x₀))
    set K := Nat.find hex with hK
    have hKspec : 1 ≤ K ∧ c ^ K ≤ unsolved ω b K := Nat.find_spec hex
    obtain ⟨hK1, hKc⟩ := hKspec
    have hbefore : ∀ k, 1 ≤ k → k < K → unsolved ω b k < c ^ k := fun k hk1 hkK =>
      lt_of_not_ge fun h => Nat.find_min hex hkK ⟨hk1, h⟩
    have hK2 : 2 ≤ K := by
      by_contra h
      have : K = 1 := by omega
      rw [this, hone] at hKc
      linarith [pow_one c]
    -- the ratios of consecutive sums do not decrease
    set ρ : ℕ → ℝ := fun k => unsolved ω b (k + 1) / unsolved ω b k with hρ
    have hρmono : Monotone ρ := by
      refine monotone_nat_of_le_succ fun k => ?_
      simp only [hρ]
      rw [div_le_div_iff₀ (hpos k) (hpos (k + 1))]
      nlinarith [unsolved_sq_le hω hb k]
    have hρK : c < ρ (K - 1) := by
      have h1 := hbefore (K - 1) (by omega) (by omega)
      have h2 : K - 1 + 1 = K := by omega
      simp only [hρ, h2]
      rw [lt_div_iff₀ (hpos (K - 1))]
      have : c ^ K = c * c ^ (K - 1) := by rw [← pow_succ', h2]
      nlinarith
    have hafter : ∀ j, c ^ (K + j) ≤ unsolved ω b (K + j) ∧
        c ^ (K + j + 1) < unsolved ω b (K + j + 1) := by
      intro j
      induction j with
      | zero =>
        refine ⟨by simpa using hKc, ?_⟩
        have hr : c < unsolved ω b (K + 1) / unsolved ω b K :=
          hρK.trans_le (hρmono (by omega : K - 1 ≤ K))
        rw [lt_div_iff₀ (hpos K)] at hr
        rw [pow_succ, add_zero]
        nlinarith [hpos K]
      | succ j ih =>
        refine ⟨by rw [← add_assoc]; exact ih.2.le, ?_⟩
        have hr : c < unsolved ω b (K + (j + 1) + 1) / unsolved ω b (K + (j + 1)) :=
          hρK.trans_le (hρmono (by omega : K - 1 ≤ K + (j + 1)))
        rw [lt_div_iff₀ (hpos _)] at hr
        have hprev : c ^ (K + (j + 1)) ≤ unsolved ω b (K + (j + 1)) := by
          rw [← add_assoc]; exact ih.2.le
        rw [pow_succ]
        nlinarith [hpos (K + (j + 1))]
    refine ⟨K, hK2, hbefore, hKc, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = K + j + 1 := ⟨k - K - 1, by omega⟩
    exact (hafter j).2

/-! ### Two changes of order -/

/-- **For two models on five problems of weight $1/5$, the first failing them with probabilities
$0, 0, 3/4, 3/4, 3/4$ and the second with probabilities $1/4, 1/4, 1/2, 1/2, 1$, the first leaves
the smaller expected share unsolved after one attempt, the second after two, and the first again
after every number $k \ge 3$ of independent attempts.** For a model that fails the problem $x$ with
probability $a(x)$ in each of $k$ independent attempts, the expected share left unsolved is
$\sum_x \frac15 a(x)^k$. With $A(k)$ for the first model and $B(k)$ for the second:

1. $B(1) - A(1) = 1/20$;
2. $B(2) - A(2) = -1/80$;
3. $B(3) - A(3) = 1/320$;
4. $A(k) < B(k)$ for every $k \ge 3$.

Source: derived here. -/
theorem order_changes_twice :
    unsolved (fun _ : Fin 5 => (1 / 5 : ℝ)) ![1 / 4, 1 / 4, 1 / 2, 1 / 2, 1] 1 -
        unsolved (fun _ : Fin 5 => (1 / 5 : ℝ)) ![0, 0, 3 / 4, 3 / 4, 3 / 4] 1 = 1 / 20 ∧
      unsolved (fun _ : Fin 5 => (1 / 5 : ℝ)) ![1 / 4, 1 / 4, 1 / 2, 1 / 2, 1] 2 -
        unsolved (fun _ : Fin 5 => (1 / 5 : ℝ)) ![0, 0, 3 / 4, 3 / 4, 3 / 4] 2 = -1 / 80 ∧
      unsolved (fun _ : Fin 5 => (1 / 5 : ℝ)) ![1 / 4, 1 / 4, 1 / 2, 1 / 2, 1] 3 -
        unsolved (fun _ : Fin 5 => (1 / 5 : ℝ)) ![0, 0, 3 / 4, 3 / 4, 3 / 4] 3 = 1 / 320 ∧
      ∀ k, 3 ≤ k → unsolved (fun _ : Fin 5 => (1 / 5 : ℝ)) ![0, 0, 3 / 4, 3 / 4, 3 / 4] k <
        unsolved (fun _ : Fin 5 => (1 / 5 : ℝ)) ![1 / 4, 1 / 4, 1 / 2, 1 / 2, 1] k := by
  refine ⟨by norm_num [unsolved, Fin.sum_univ_five], by norm_num [unsolved, Fin.sum_univ_five],
    by norm_num [unsolved, Fin.sum_univ_five], fun k hk => ?_⟩
  simp only [unsolved, Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four]
  rw [zero_pow (by omega)]
  have h14 : (0 : ℝ) ≤ (1 / 4) ^ k := by positivity
  have h12 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  rcases (show k = 3 ∨ 4 ≤ k by omega) with rfl | h4
  · norm_num
  · have h34 : ((3 : ℝ) / 4) ^ k ≤ (3 / 4) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h4
    norm_num at h34 ⊢
    nlinarith

end Cslib.MachineLearning.VerifiableRewards.OrderByAttempts
