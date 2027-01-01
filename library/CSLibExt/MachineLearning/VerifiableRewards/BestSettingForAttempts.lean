/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.PassAtK
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# With more attempts, spread the answers

A model has a setting: a temperature, a prompt, a style of work. With one attempt per problem one
setting is best. Is the same setting best when a problem counts as solved if one of $k$ attempts
is right?

On a problem where one attempt succeeds with probability $p$, one of $k$ independent attempts
succeeds with probability $\mathrm{pass@}k(p) = 1 - (1 - p)^k$; over problems with weights
$\omega(x) \ge 0$ the expected weight solved is $\sum_x \omega(x)\,\mathrm{pass@}k(p(x))$, an
expected share when the weights have total $1$. The theorems permit the real numbers and weights
stated in their hypotheses, for instance a weight of any sign on the easy problem and failure
numbers above $1$; for these they compare the sums only.

* `one_problem`: for one problem of positive weight, success numbers at most $1$ and $k \ge 1$, one
  setting solves at least as much as another exactly when its success number is at least as large,
  whatever $k \ge 1$.
* `twoProblems`: the weighted expression for $k$ attempts on an easy and a hard problem.
* `easy_and_hard`: for failure numbers $0 \le a_2 \le a_1 \le b_1 \le b_2$, $a_i$ on the easy
  problem and $b_i$ on the hard one, if the first setting solves at least as much as the second (or
  more) with $k \ge 1$ attempts, it does so with every larger number of attempts.
* `temperature_example`: two problems of weight $1/2$ with two answers, where the right answer has
  the logit $g > 0$ above the wrong one in the first and $g$ below it in the second. With one
  attempt the expected share solved is $1/2$ at every temperature $T > 0$; with $k \ge 2$ attempts
  it grows strictly with $T$, from $1/2$ as $T \downarrow 0$ to $1 - 2^{-k}$ as $T \to +\infty$.

**Reading.** A setting chosen for one attempt need not be the one for a hundred: tune the
temperature with the number of attempts that will be used. In the example, lowering the positive
temperature concentrates the draws on the answer with the largest logit; for $k \ge 2$ the
probability that the $k$ independent answers are not all identical increases strictly with the
temperature. In this binary example with equal weights and opposite equal gaps, no finite positive
temperature maximizes the expected share solved with $k \ge 2$ attempts. Suppose that each of the
two equally weighted problems has one right and $m \ge 1$ wrong answers with fixed finite logits,
that the right answer has the unique largest logit on the easy problem, and that it has a smaller
logit than some wrong answer on the hard one. For fixed $k \ge 1$ the expected share solved tends to
$1/2$ as $T \downarrow 0$ and to $1 - (1 - 1/(m + 1))^k$ as $T \to +\infty$; the second limit is
below $1/2$ exactly when $(1 - 1/(m + 1))^k > 1/2$, for instance when $m + 1 > 2k$ (not formalized).

Nothing is claimed on whether the best temperature always grows with $k$, on a rule for real models
or on attempts that depend on each other.

## References

* [M. Chen et al., *Evaluating large language models trained on code*][chen2021evaluating] (not
  read; unverified), for counting a problem as solved when one of $k$ attempts is right.
* Levin and Peres, with contributions by Wilmer, *Markov Chains and Mixing Times*, 2nd ed., Example
  3.2 (pp. 39–40) (not read; unverified), for the zero-temperature limit of a Gibbs law.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.BestSettingForAttempts

open Finset Filter Topology Real

/-! ### One problem -/

/-- **For one problem of positive weight, numbers $s(x_0), s'(x_0) \le 1$ and $k \ge 1$ attempts,
the weighted sum of $1 - (1 - s(x))^k$ is at most that of $1 - (1 - s'(x))^k$ exactly when
$s(x_0) \le s'(x_0)$.** Let $X$ be a finite set of problems with weights $\omega(x)$, with
$\omega(x_0) > 0$ and $\omega(x) = 0$ for $x \ne x_0$. For a number $p$ let
$\mathrm{pass@}k(p) = 1 - (1 - p)^k$; for $p \in [0, 1]$ it is the probability that one of $k$
independent attempts, each successful with probability $p$, succeeds. Let $s, s'$ be real functions
on $X$ with $s(x_0) \le 1$ and $s'(x_0) \le 1$, and let $k \ge 1$. Then
$\sum_x \omega(x)\,\mathrm{pass@}k(s(x)) \le \sum_x \omega(x)\,\mathrm{pass@}k(s'(x))$ if and only
if $s(x_0) \le s'(x_0)$. For numbers in $[0, 1]$ and independent attempts the two sums are the
expected weights solved.

Source: derived here. -/
theorem one_problem {X : Type*} [Fintype X] {ω : X → ℝ} {x₀ : X} (hx₀ : 0 < ω x₀)
    (hzero : ∀ x, x ≠ x₀ → ω x = 0) {s s' : X → ℝ} (hs : s x₀ ≤ 1) (hs' : s' x₀ ≤ 1) {k : ℕ}
    (hk : 1 ≤ k) :
    ∑ x, ω x * passAtK k (s x) ≤ ∑ x, ω x * passAtK k (s' x) ↔ s x₀ ≤ s' x₀ := by
  classical
  have hsum : ∀ t : X → ℝ, ∑ x, ω x * passAtK k (t x) = ω x₀ * passAtK k (t x₀) := fun t =>
    Fintype.sum_eq_single x₀ fun x hx => by rw [hzero x hx, zero_mul]
  rw [hsum, hsum, mul_le_mul_iff_of_pos_left hx₀]
  simp only [passAtK, sub_le_sub_iff_left]
  rw [pow_le_pow_iff_left₀ (by linarith) (by linarith) (by omega)]
  constructor <;> intro h <;> linarith

/-! ### An easy and a hard problem -/

-- The tangent of `t ^ (n + 1)` at `q` lies below the curve.
private theorem tangent_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) :
    q ^ n * ((n + 1) * p - n * q) ≤ p ^ (n + 1) := by
  rcases hq.eq_or_lt with rfl | hq'
  · rcases n with _ | n
    · simp
    · simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        zero_pow, zero_mul]
      positivity
  · have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ p / q - 1 by
      have : 0 ≤ p / q := div_nonneg hp hq'.le
      linarith) (n + 1)
    rw [add_sub_cancel, div_pow] at hb
    rw [le_div_iff₀ (pow_pos hq' _)] at hb
    have hqn : q ^ (n + 1) = q ^ n * q := pow_succ q n
    have : (1 + (n + 1 : ℕ) * (p / q - 1)) * q ^ (n + 1) =
        q ^ n * ((n + 1) * p - n * q) := by
      rw [hqn]
      field_simp
      push_cast
      ring
    linarith

-- The increments of the powers over an interval that lies below another one.
private theorem increment_ratio_le {x y u v : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hxu : x ≤ u)
    (huv : u ≤ v) {k : ℕ} (hk : 1 ≤ k) :
    (x ^ (k + 1) - y ^ (k + 1)) * (v ^ k - u ^ k) ≤
      (x ^ k - y ^ k) * (v ^ (k + 1) - u ^ (k + 1)) := by
  have hx : 0 ≤ x := hy.trans hyx
  have hu : 0 ≤ u := hx.trans hxu
  have hv : 0 ≤ v := hu.trans huv
  have hU := tangent_le hx hy k
  have hL := tangent_le hu hv k
  have hDa : 0 ≤ x ^ k - y ^ k := sub_nonneg.2 (pow_le_pow_left₀ hy hyx k)
  have hDb : 0 ≤ v ^ k - u ^ k := sub_nonneg.2 (pow_le_pow_left₀ hu huv k)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  -- `k Δ_{k+1}(x, y) ≤ (k + 1) x Δ_k(x, y)` and `(k + 1) u Δ_k(v, u) ≤ k Δ_{k+1}(v, u)`
  have h1 : (k : ℝ) * (x ^ (k + 1) - y ^ (k + 1)) ≤ (k + 1) * x * (x ^ k - y ^ k) := by
    rw [pow_succ x k, pow_succ y k]
    rw [pow_succ x k] at hU
    linear_combination hU
  have h2 : (k + 1) * u * (v ^ k - u ^ k) ≤ (k : ℝ) * (v ^ (k + 1) - u ^ (k + 1)) := by
    rw [pow_succ v k, pow_succ u k]
    rw [pow_succ u k] at hL
    linear_combination hL
  have h3 : (k : ℝ) * ((x ^ (k + 1) - y ^ (k + 1)) * (v ^ k - u ^ k)) ≤
      (k : ℝ) * ((x ^ k - y ^ k) * (v ^ (k + 1) - u ^ (k + 1))) := by
    calc (k : ℝ) * ((x ^ (k + 1) - y ^ (k + 1)) * (v ^ k - u ^ k))
      _ = ((k : ℝ) * (x ^ (k + 1) - y ^ (k + 1))) * (v ^ k - u ^ k) := by ring
      _ ≤ ((k + 1) * x * (x ^ k - y ^ k)) * (v ^ k - u ^ k) :=
          mul_le_mul_of_nonneg_right h1 hDb
      _ ≤ ((k + 1) * u * (x ^ k - y ^ k)) * (v ^ k - u ^ k) := by
          have : (k + 1 : ℝ) * x ≤ (k + 1) * u := by nlinarith
          nlinarith [mul_nonneg hDa hDb]
      _ = (x ^ k - y ^ k) * ((k + 1) * u * (v ^ k - u ^ k)) := by ring
      _ ≤ (x ^ k - y ^ k) * ((k : ℝ) * (v ^ (k + 1) - u ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left h2 hDa
      _ = (k : ℝ) * ((x ^ k - y ^ k) * (v ^ (k + 1) - u ^ (k + 1))) := by ring
  exact le_of_mul_le_mul_left h3 hk'

/-- **The weighted expression for two problems.** For real weights $\omega_E$ and $\omega_H$, real
numbers $a$ and $b$ and an integer $k \ge 0$, the number
$P_k(a, b) = \omega_E (1 - a^k) + \omega_H (1 - b^k)$. For nonnegative weights, failure
probabilities $a, b \in [0, 1]$ of one attempt on the easy and on the hard problem and independent
attempts, it is the expected weight of the problems solved by one of $k$ attempts, an expected share
when the weights have total $1$.

Source: introduced here. -/
def twoProblems (ωE ωH a b : ℝ) (k : ℕ) : ℝ := ωE * (1 - a ^ k) + ωH * (1 - b ^ k)

/-- **For an easy and a hard problem with weights $\omega_E$ and $\omega_H \ge 0$ and two settings
with failure numbers $0 \le a_2 \le a_1 \le b_1 \le b_2$, $a_i$ on the easy problem and $b_i$ on the
hard one, if $\omega_E (1 - a_1^k) + \omega_H (1 - b_1^k)$ is at least the same expression for the
second setting for some $k \ge 1$, then it is so for every larger exponent, and the same holds with
strictly larger.** For numbers $a, b$ let $P_k(a, b) = \omega_E (1 - a^k) + \omega_H (1 - b^k)$;
when $a, b \in [0, 1]$ are the probabilities that one attempt fails on the easy and on the hard
problem and the attempts are independent, $P_k(a, b)$ is the expected weight solved by one of $k$
attempts. Let $\omega_H \ge 0$, $0 \le a_2 \le a_1 \le b_1 \le b_2$ and $k \ge 1$: the first setting
$(a_1, b_1)$ fails the easy problem at least as often as the second $(a_2, b_2)$ and the hard
problem at most as often, and on both settings the easy problem fails at most as often as the hard
one. Then:

1. if $P_k(a_2, b_2) \le P_k(a_1, b_1)$, then $P_j(a_2, b_2) \le P_j(a_1, b_1)$ for every $j \ge k$;
2. if $P_k(a_2, b_2) < P_k(a_1, b_1)$, then $P_j(a_2, b_2) < P_j(a_1, b_1)$ for every $j \ge k$.

Source: derived here. -/
theorem easy_and_hard {ωE ωH a₁ a₂ b₁ b₂ : ℝ} (hωH : 0 ≤ ωH) (ha₂ : 0 ≤ a₂) (ha : a₂ ≤ a₁)
    (hab : a₁ ≤ b₁) (hb : b₁ ≤ b₂) {k : ℕ} (hk : 1 ≤ k) :
    (twoProblems ωE ωH a₂ b₂ k ≤ twoProblems ωE ωH a₁ b₁ k →
      ∀ j, k ≤ j → twoProblems ωE ωH a₂ b₂ j ≤ twoProblems ωE ωH a₁ b₁ j) ∧
    (twoProblems ωE ωH a₂ b₂ k < twoProblems ωE ωH a₁ b₁ k →
      ∀ j, k ≤ j → twoProblems ωE ωH a₂ b₂ j < twoProblems ωE ωH a₁ b₁ j) := by
  have ha₁ : 0 ≤ a₁ := ha₂.trans ha
  have hb₁ : 0 ≤ b₁ := ha₁.trans hab
  -- the step from `n` to `n + 1` attempts, in the form `ωE Δ(a) ≤ ωH Δ(b)`
  have hstep : ∀ n, 1 ≤ n →
      ωE * (a₁ ^ n - a₂ ^ n) ≤ ωH * (b₂ ^ n - b₁ ^ n) →
        ωE * (a₁ ^ (n + 1) - a₂ ^ (n + 1)) ≤ ωH * (b₂ ^ (n + 1) - b₁ ^ (n + 1)) := by
    intro n hn h
    have hkey := increment_ratio_le ha₂ ha hab hb hn
    have hDb1 : 0 ≤ b₂ ^ (n + 1) - b₁ ^ (n + 1) := sub_nonneg.2 (pow_le_pow_left₀ hb₁ hb _)
    rcases ha.eq_or_lt with heq | hlt
    · rw [heq, sub_self, mul_zero]
      exact mul_nonneg hωH hDb1
    · have hDa : 0 < a₁ ^ n - a₂ ^ n := sub_pos.2 (pow_lt_pow_left₀ hlt ha₂ (by omega))
      have hDa1 : 0 ≤ a₁ ^ (n + 1) - a₂ ^ (n + 1) := sub_nonneg.2 (pow_le_pow_left₀ ha₂ ha _)
      have h1 := mul_le_mul_of_nonneg_right h (hDa1)
      have h2 := mul_le_mul_of_nonneg_left hkey hωH
      refine le_of_mul_le_mul_right ?_ hDa
      nlinarith
  have hstep' : ∀ n, 1 ≤ n →
      ωE * (a₁ ^ n - a₂ ^ n) < ωH * (b₂ ^ n - b₁ ^ n) →
        ωE * (a₁ ^ (n + 1) - a₂ ^ (n + 1)) < ωH * (b₂ ^ (n + 1) - b₁ ^ (n + 1)) := by
    intro n hn h
    have hkey := increment_ratio_le ha₂ ha hab hb hn
    rcases ha.eq_or_lt with heq | hlt
    · rw [heq, sub_self, mul_zero] at h ⊢
      have hωH' : 0 < ωH := by
        by_contra hc
        have : ωH = 0 := le_antisymm (not_lt.1 hc) hωH
        rw [this, zero_mul] at h
        exact lt_irrefl _ h
      have hb' : b₁ < b₂ := by
        by_contra hc
        rw [show b₂ = b₁ from le_antisymm (not_lt.1 hc) hb, sub_self, mul_zero] at h
        exact lt_irrefl _ h
      exact mul_pos hωH' (sub_pos.2 (pow_lt_pow_left₀ hb' hb₁ (by omega)))
    · have hDa : 0 < a₁ ^ n - a₂ ^ n := sub_pos.2 (pow_lt_pow_left₀ hlt ha₂ (by omega))
      have hDa1 : 0 < a₁ ^ (n + 1) - a₂ ^ (n + 1) :=
        sub_pos.2 (pow_lt_pow_left₀ hlt ha₂ (by omega))
      have h1 := mul_lt_mul_of_pos_right h hDa1
      have h2 := mul_le_mul_of_nonneg_left hkey hωH
      refine lt_of_mul_lt_mul_right ?_ hDa.le
      nlinarith
  have hiff : ∀ n, (twoProblems ωE ωH a₂ b₂ n ≤ twoProblems ωE ωH a₁ b₁ n ↔
      ωE * (a₁ ^ n - a₂ ^ n) ≤ ωH * (b₂ ^ n - b₁ ^ n)) := fun n => by
    simp only [twoProblems]
    constructor <;> intro h <;> linarith
  have hiff' : ∀ n, (twoProblems ωE ωH a₂ b₂ n < twoProblems ωE ωH a₁ b₁ n ↔
      ωE * (a₁ ^ n - a₂ ^ n) < ωH * (b₂ ^ n - b₁ ^ n)) := fun n => by
    simp only [twoProblems]
    constructor <;> intro h <;> linarith
  refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · rw [hiff] at h ⊢
    induction j, hj using Nat.le_induction with
    | base => exact h
    | succ n hn ih => exact hstep n (by omega) ih
  · rw [hiff'] at h ⊢
    induction j, hj using Nat.le_induction with
    | base => exact h
    | succ n hn ih => exact hstep' n (by omega) ih

/-! ### Temperature -/

-- The success with `k` attempts in the example, in terms of `σ = σ(g / T)`.
private theorem example_eq (g T : ℝ) (k : ℕ) :
    passAtK k (sigmoid (g / T)) / 2 + passAtK k (sigmoid (-g / T)) / 2 =
      1 - (sigmoid (g / T) ^ k + (1 - sigmoid (g / T)) ^ k) / 2 := by
  rw [neg_div, sigmoid_neg]
  simp only [passAtK, sub_sub_cancel]
  ring

-- The sum `s ^ k + (1 - s) ^ k` grows strictly on `[1/2, 1]` for `k ≥ 2`.
private theorem sum_pow_lt {s t : ℝ} (hs : 1 / 2 < s) (hst : s < t) (ht : t ≤ 1) {k : ℕ}
    (hk : 2 ≤ k) : s ^ k + (1 - s) ^ k < t ^ k + (1 - t) ^ k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hs0 : 0 ≤ s := by linarith
  have ht0 : 0 ≤ t := by linarith
  have h1s : 0 ≤ 1 - s := by linarith
  have h1t : 0 ≤ 1 - t := by linarith
  have hA := tangent_le ht0 hs0 n
  have hB := tangent_le h1t h1s n
  have hlt : (1 - s) ^ n < s ^ n := pow_lt_pow_left₀ (by linarith) h1s (by omega)
  have hts : 0 < t - s := by linarith
  have hC : (n + 1 : ℝ) * (1 - s) ^ n * (t - s) < (n + 1) * s ^ n * (t - s) := by
    have : (0 : ℝ) < n + 1 := by positivity
    have := mul_lt_mul_of_pos_left hlt this
    exact mul_lt_mul_of_pos_right this hts
  rw [pow_succ t n] at hA
  rw [pow_succ (1 - t) n] at hB
  rw [pow_succ s n, pow_succ t n, pow_succ (1 - s) n, pow_succ (1 - t) n]
  linarith

/-- **For two problems of weight $1/2$ with two answers each, the right answer having the logit
$g > 0$ above the wrong one in the first problem and $g$ below it in the second, the expected share
solved at temperature $T$ is $1/2$ for every $T$ with one attempt, and for $k \ge 2$ independent
attempts it equals $1 - (\sigma^k + (1 - \sigma)^k)/2$ with $\sigma = \sigma(g/T)$, grows strictly
with $T > 0$, tends to $1/2$ as $T \downarrow 0$ and to $1 - 2^{-k}$ as $T \to +\infty$.** Let
$\sigma(z) = 1/(1 + e^{-z})$. At temperature $T$ one attempt answers right with probability
$\sigma(g/T)$ on the first problem and $\sigma(-g/T)$ on the second, and for a number $p$ let
$\mathrm{pass@}k(p) = 1 - (1 - p)^k$, the probability that one of $k$ independent attempts succeeds
when $p \in [0, 1]$. Let
$S_k(T) = \mathrm{pass@}k(\sigma(g/T))/2 + \mathrm{pass@}k(\sigma(-g/T))/2$, and let $g > 0$. Then:

1. $S_1(T) = 1/2$ for every real $T$;
2. for every $k \ge 2$ and every real $T$, $S_k(T) = 1 - (\sigma(g/T)^k + (1 - \sigma(g/T))^k)/2$;
3. for every $k \ge 2$, $S_k$ is strictly increasing on $(0, \infty)$;
4. for every $k \ge 2$, $S_k(T) \to 1/2$ as $T \downarrow 0$;
5. for every $k \ge 2$, $S_k(T) \to 1 - 2^{-k}$ as $T \to +\infty$.

For $T > 0$ the number $S_k(T)$ is the expected share solved; for $T \le 0$ items 1 and 2 are
identities only, with $g/0 = 0$.

Source: derived here. The limit in item 4 also follows from the concentration of a Gibbs law on the
states of least energy as $T \downarrow 0$, with the energies $0$ and $g$ of the right and the wrong
answer in the first problem and $g$ and $0$ in the second, and the continuity of
$p \mapsto \mathrm{pass@}k(p)$; for that Gibbs limit the library cites Levin and Peres, with
contributions by Wilmer, *Markov Chains and Mixing Times*, 2nd ed., Example 3.2 (pp. 39–40) (not
read; unverified). -/
theorem temperature_example {g : ℝ} (hg : 0 < g) :
    (∀ T : ℝ, passAtK 1 (sigmoid (g / T)) / 2 + passAtK 1 (sigmoid (-g / T)) / 2 = 1 / 2) ∧
      ∀ k, 2 ≤ k →
        (∀ T : ℝ, passAtK k (sigmoid (g / T)) / 2 + passAtK k (sigmoid (-g / T)) / 2 =
          1 - (sigmoid (g / T) ^ k + (1 - sigmoid (g / T)) ^ k) / 2) ∧
        StrictMonoOn (fun T => passAtK k (sigmoid (g / T)) / 2 +
          passAtK k (sigmoid (-g / T)) / 2) (Set.Ioi 0) ∧
        Tendsto (fun T => passAtK k (sigmoid (g / T)) / 2 + passAtK k (sigmoid (-g / T)) / 2)
          (𝓝[>] 0) (𝓝 (1 / 2)) ∧
        Tendsto (fun T => passAtK k (sigmoid (g / T)) / 2 + passAtK k (sigmoid (-g / T)) / 2)
          atTop (𝓝 (1 - (1 / 2) ^ k)) := by
  have hhalf : ∀ T : ℝ, 0 < T → 1 / 2 < sigmoid (g / T) := fun T hT => by
    rw [one_div, ← sigmoid_zero]
    exact sigmoid_lt (div_pos hg hT)
  refine ⟨fun T => by rw [example_eq]; ring, fun k hk => ⟨fun T => example_eq g T k, ?_, ?_, ?_⟩⟩
  · intro T₁ hT₁ T₂ hT₂ h12
    simp only [example_eq]
    have hσ : sigmoid (g / T₂) < sigmoid (g / T₁) :=
      sigmoid_lt (div_lt_div_of_pos_left hg (Set.mem_Ioi.1 hT₁) h12)
    have := sum_pow_lt (hhalf T₂ hT₂) hσ (sigmoid_le_one _) hk
    linarith
  · have hlim : Tendsto (fun T : ℝ => sigmoid (g / T)) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_sigmoid_atTop.comp ?_
      exact ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hg).congr fun T =>
        (div_eq_mul_inv g T).symm
    have hcont : Continuous fun σ : ℝ => 1 - (σ ^ k + (1 - σ) ^ k) / 2 := by fun_prop
    have := (hcont.tendsto 1).comp hlim
    simp only [Function.comp_def, sub_self, one_pow, zero_pow (by omega : k ≠ 0),
      add_zero] at this
    have hv : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hv] at this
    simp only [example_eq]
    exact this
  · have hlim : Tendsto (fun T : ℝ => sigmoid (g / T)) atTop (𝓝 (1 / 2)) := by
      rw [one_div, ← sigmoid_zero]
      exact (continuous_sigmoid.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)
    have hcont : Continuous fun σ : ℝ => 1 - (σ ^ k + (1 - σ) ^ k) / 2 := by fun_prop
    have := (hcont.tendsto (1 / 2)).comp hlim
    have hv : (1 : ℝ) - ((1 / 2) ^ k + (1 - 1 / 2) ^ k) / 2 = 1 - (1 / 2) ^ k := by
      norm_num
    rw [hv] at this
    simp only [example_eq]
    exact this

end Cslib.MachineLearning.VerifiableRewards.BestSettingForAttempts
