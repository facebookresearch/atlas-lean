/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import MathlibExt.Probability.ProbabilityMassFunction.ScoreFunction

/-! # Policy gradients when decisions are taken more and more often

An agent acts during a time $T$ and takes $n$ decisions, one every $T/n$. The score-function
estimate of the gradient multiplies the total reward, minus a baseline, by the sum of the $n$
scores. What happens to its variance when $n$ grows, and which estimate stays good?

**Setting.** A finite set $A$ of actions with probabilities $p(a)$, velocities $v(a)$ and scores
$\psi(a)$ of mean zero, $\sum_a p(a)\, \psi(a) = 0$, such as the derivative of $\log p$ with respect
to one parameter. The $n$ actions are drawn independently from $p$, a law that does not depend on
the position; the position after the time $T$ is $x = \frac{T}{n} \sum_k v(a_k)$ and the reward
$c x + d$ is linear in it. Write $\bar v = \sum_a p(a)\, v(a)$, $g = \sum_a p(a)\, v(a)\, \psi(a)$,
$J = c T \bar v + d$ for the mean reward, $I = \sum_a p(a)\, \psi(a)^2$,
$s^2 = \sum_a p(a) (v(a) - \bar v)^2$, $m_3 = \sum_a p(a) (v(a) - \bar v)\, \psi(a)^2$ and
$m_4 = \sum_a p(a) (v(a) - \bar v)^2 \psi(a)^2$. The theorems need only weights of sum $1$; for
other weights than a law the expectations are weighted sums.

* `scoreEstimate`: the score-function estimate $G_b = (c x + d - b) \sum_k \psi(a_k)$ with a
  baseline $b$.
* `localEstimate`: the estimate $L = \frac{c T}{n} \sum_k (v(a_k) - \bar v)\, \psi(a_k)$, which
  credits every action only with the change it makes to the reward.
* `means_of_estimates`: for $n \ge 1$, $\mathbb{E} G_b = \mathbb{E} L = c T g$ for every baseline
  $b$.
* `derivative_of_mean_reward`: for a family of laws $p_\theta$ with positive masses differentiable
  at $\theta$ and $\psi$ the derivative of $\log p_\theta$, the derivative of $J$ at $\theta$ is
  $c T g$, and $\psi$ has mean zero.
* `variance_of_score_estimate`: for $n \ge 1$, $\mathrm{Var}\, G_b$ is the sum of
  $(J - b)^2 n I + 2 (J - b) c T m_3$ and
  $c^2 T^2 \bigl(m_4/n + (1 - 1/n)(s^2 I + 2 g^2) - g^2\bigr)$.
* `variance_growth`: as $n \to \infty$, $\mathrm{Var}\, G_b / n \to (J - b)^2 I$; the variance tends
  to infinity when $b \ne J$ and $I > 0$; for $b = J$ it tends to $c^2 T^2 (s^2 I + g^2)$, which is
  positive when $c T \ne 0$, $s^2 > 0$ and $I > 0$.
* `variance_of_local_estimate`: for $n \ge 1$, $\mathrm{Var}\, L = c^2 T^2 (m_4 - g^2)/n$, which
  tends to $0$.
* `best_baseline`: for $n \ge 1$ and $I > 0$, the baseline that minimizes $\mathrm{Var}\, G_b$ is
  $J + c T m_3/(n I)$, and it tends to $J$.

**Reading.** For $n \ge 1$ decisions drawn independently from a law that does not depend on the
position, a reward linear in the position after the time $T$ and scores of mean zero: relative to
$b = J$, the variance of the score-function estimate divided by $n$ changes by
$(J - b)^2 I + 2 (J - b) c T m_3/n$, so the variance grows linearly in $n$ when $b \ne J$ and
$I > 0$; with the exact baseline $b = J$ the variance stays bounded and tends to
$c^2 T^2 (s^2 I + g^2)$, which does not vanish when $c T \ne 0$, $s^2 > 0$ and $I > 0$; the estimate
that credits every action with its own change has variance $c^2 T^2 (m_4 - g^2)/n$, which tends to
$0$. For example, take two actions of probability $1/2$ with $v = \psi = 1$ for the first and
$v = \psi = -1$ for the second ($\psi$ is the derivative at $\theta = 0$ of $\log p_\theta$ for the
law $p_\theta = (\sigma(2\theta), 1 - \sigma(2\theta))$, with $\sigma$ the logistic function), and
$T = c = 1$, $d = 0$. Then $J = 0$, $I = s^2 = g = m_4 = 1$ and $m_3 = 0$, so that
$\mathrm{Var}\, G_b = b^2 n + 2 - 2/n$ and $\mathrm{Var}\, L = 0$: with the baseline $b = 1/10$ and
$n = 1000$ decisions the variance is $11.998$, against $1.998$ for $b = 0$. The example can be
solved exactly because the velocities do not depend on the position and the reward is linear in it.

**Not claimed:** velocities or laws that depend on the position, rewards that are not linear in the
position, or dependent actions.

## References

* R. J. Williams, *Simple statistical gradient-following algorithms for connectionist reinforcement
  learning*, Machine Learning 8 (1992), 229–256 (not read; unverified), for the likelihood-ratio
  estimate with a baseline.
* R. Munos, *Policy Gradient in Continuous Time*, Journal of Machine Learning Research 7, 2006 (not
  read; unverified), whose subjects are that the variance of
  likelihood-ratio estimates grows without bound as the time step goes to $0$, and an estimate along
  the path that converges to the gradient.
* [R. S. Sutton, D. McAllester, S. Singh and Y. Mansour, *Policy gradient methods for reinforcement
  learning with function approximation*, NIPS 1999 (Theorem 1)][sutton1999policy] (not read;
  unverified).
* [A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*,
  monograph draft (rltheorybook.github.io) (Section 9.1)][agarwal-rltheorybook] (not read;
  unverified).
* C. P. Robert and G. Casella, *Monte Carlo Statistical Methods*, 2nd ed., Springer, 2004, §3.2 (not
  read; unverified).
* Art B. Owen, *Monte Carlo Theory, Methods and Examples*, 2013, chapter 8, §8.9, p. 29 (not read;
  unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.ScoreGradientTimeStep

open Finset Filter Topology
open MathlibExt.Probability.FiniteProbability

variable {A : Type*} [Fintype A]

/-- **The score-function estimate after $n$ decisions with a baseline.** Let $A$ be a set,
$v, \psi : A \to \mathbb{R}$, let $T$, $c$, $d$ and $b$ be real numbers and $n$ a natural number.
For actions $a_1, \dots, a_n \in A$ let $x = \frac{T}{n} \sum_k v(a_k)$ be the position after the
time $T$ (with $x = 0$ when $n = 0$). The estimate is $G_b = (c x + d - b) \sum_k \psi(a_k)$: the
reward $c x + d$ minus the baseline $b$, times the sum of the scores.

Source: introduced here; it is the likelihood-ratio estimate with a baseline, known as REINFORCE, of
R. J. Williams, *Simple statistical gradient-following algorithms for connectionist reinforcement
learning*, Machine Learning 8 (1992), 229–256 (not read; unverified). -/
noncomputable def scoreEstimate (T c d b : ℝ) (v ψ : A → ℝ) (n : ℕ) (ω : Fin n → A) : ℝ :=
  (c * (T / n * ∑ k, v (ω k)) + d - b) * ∑ k, ψ (ω k)

/-- **The estimate that credits every action with its own change.** Let $A$ be a finite set, $p(a)$
real weights and $v, \psi : A \to \mathbb{R}$, let $T$ and $c$ be real numbers and $n$ a natural
number, and put $\bar v = \sum_a p(a)\, v(a)$. For actions $a_1, \dots, a_n \in A$ the estimate is
$L = \frac{c T}{n} \sum_k (v(a_k) - \bar v)\, \psi(a_k)$ (with $L = 0$ when $n = 0$): the action
$a_k$ is credited with the change $\frac{c T}{n} (v(a_k) - \bar v)$ that it makes to the reward,
times its score.

Source: introduced here. -/
noncomputable def localEstimate (T c : ℝ) (p v ψ : A → ℝ) (n : ℕ) (ω : Fin n → A) : ℝ :=
  c * T / n * ∑ k, (v (ω k) - ∑ a, p a * v a) * ψ (ω k)

/-! ### Sums over the actions -/

-- Splitting off the first of `n + 1` actions.
private lemma sum_succ (p : A → ℝ) (n : ℕ) (F : (Fin (n + 1) → A) → ℝ) :
    ∑ ω : Fin (n + 1) → A, (∏ k, p (ω k)) * F ω =
      ∑ a, p a * ∑ ω : Fin n → A, (∏ k, p (ω k)) * F (Fin.cons a ω) := by
  rw [← (Fin.consEquiv (fun _ => A)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

omit [Fintype A] in
-- The sum of `f` over `n + 1` actions whose first one is `a`.
private lemma sum_cons (f : A → ℝ) {n : ℕ} (a : A) (ω : Fin n → A) :
    ∑ k, f ((Fin.cons a ω : Fin (n + 1) → A) k) = f a + ∑ k, f (ω k) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

-- Expansion of a weighted sum of `x + X`.
private lemma sum_add_one {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ) (x : ℝ) :
    ∑ ω, w ω * (x + X ω) = x * ∑ ω, w ω + ∑ ω, w ω * X ω := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

-- Expansion of a weighted sum of `(x + X)(y + Y)`.
private lemma sum_add_mul_add {Ω : Type*} [Fintype Ω] (w X Y : Ω → ℝ) (x y : ℝ) :
    ∑ ω, w ω * ((x + X ω) * (y + Y ω)) =
      x * y * ∑ ω, w ω + x * ∑ ω, w ω * Y ω + y * ∑ ω, w ω * X ω +
        ∑ ω, w ω * (X ω * Y ω) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

-- Expansion of a weighted sum of `(x + X)(y + Y)²`.
private lemma sum_add_mul_add_sq {Ω : Type*} [Fintype Ω] (w X Y : Ω → ℝ) (x y : ℝ) :
    ∑ ω, w ω * ((x + X ω) * (y + Y ω) ^ 2) =
      x * y ^ 2 * ∑ ω, w ω + 2 * x * y * ∑ ω, w ω * Y ω + x * ∑ ω, w ω * Y ω ^ 2 +
        y ^ 2 * ∑ ω, w ω * X ω + 2 * y * ∑ ω, w ω * (X ω * Y ω) +
          ∑ ω, w ω * (X ω * Y ω ^ 2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

-- Expansion of a weighted sum of `(x + X)²(y + Y)²`.
private lemma sum_add_sq_mul_add_sq {Ω : Type*} [Fintype Ω] (w X Y : Ω → ℝ) (x y : ℝ) :
    ∑ ω, w ω * ((x + X ω) ^ 2 * (y + Y ω) ^ 2) =
      x ^ 2 * y ^ 2 * ∑ ω, w ω + 2 * x ^ 2 * y * ∑ ω, w ω * Y ω +
        x ^ 2 * ∑ ω, w ω * Y ω ^ 2 + 2 * x * y ^ 2 * ∑ ω, w ω * X ω +
        4 * x * y * ∑ ω, w ω * (X ω * Y ω) + 2 * x * ∑ ω, w ω * (X ω * Y ω ^ 2) +
        y ^ 2 * ∑ ω, w ω * X ω ^ 2 + 2 * y * ∑ ω, w ω * (X ω ^ 2 * Y ω) +
        ∑ ω, w ω * (X ω ^ 2 * Y ω ^ 2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

variable {p : A → ℝ}

-- The weights of `n` actions sum to one.
private lemma mass (hp : ∑ a, p a = 1) (n : ℕ) : ∑ ω : Fin n → A, ∏ k, p (ω k) = 1 :=
  sum_pi_prod_eq_one hp

-- First moment of a sum over `n` actions.
private lemma mom1 (hp : ∑ a, p a = 1) (f : A → ℝ) (n : ℕ) :
    ∑ ω : Fin n → A, (∏ k, p (ω k)) * ∑ k, f (ω k) = n * ∑ a, p a * f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_succ]
    simp only [sum_cons, sum_add_one, mass hp, ih]
    have e : ∀ a, p a * (f a * 1 + n * ∑ a, p a * f a) =
      p a * f a + (n * ∑ a, p a * f a) * p a := fun a => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hp]
    push_cast
    ring

-- Second moment of two sums over `n` actions.
private lemma mom2 (hp : ∑ a, p a = 1) (f h : A → ℝ) (n : ℕ) :
    ∑ ω : Fin n → A, (∏ k, p (ω k)) * ((∑ k, f (ω k)) * ∑ k, h (ω k)) =
      n * ∑ a, p a * (f a * h a) + n * (n - 1) * ((∑ a, p a * f a) * ∑ a, p a * h a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_succ]
    simp only [sum_cons, sum_add_mul_add, mass hp, mom1 hp, ih]
    set F := ∑ a, p a * f a
    set H := ∑ a, p a * h a
    set Q := ∑ a, p a * (f a * h a)
    have e : ∀ a, p a * (f a * h a * 1 + f a * (n * H) + h a * (n * F) +
        (n * Q + n * (n - 1) * (F * H))) =
        p a * (f a * h a) + (n * H) * (p a * f a) + (n * F) * (p a * h a) +
          (n * Q + n * (n - 1) * (F * H)) * p a := fun a => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hp]
    push_cast
    ring

-- Third moment `E[(Σ u)(Σ ψ)²]` of centered sums over `n` actions.
private lemma mom3 (hp : ∑ a, p a = 1) {u ψ : A → ℝ} (hu : ∑ a, p a * u a = 0)
    (hψ : ∑ a, p a * ψ a = 0) (n : ℕ) :
    ∑ ω : Fin n → A, (∏ k, p (ω k)) * ((∑ k, u (ω k)) * (∑ k, ψ (ω k)) ^ 2) =
      n * ∑ a, p a * (u a * ψ a ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_succ]
    simp only [sum_cons, sum_add_mul_add_sq, mass hp, mom1 hp, ih, hu, hψ]
    have h2 := mom2 hp ψ ψ n
    have h3 := mom2 hp u ψ n
    simp only [hu, hψ, mul_zero, add_zero] at h2 h3
    simp only [sq] at h2 ⊢
    rw [h2, h3]
    set G := ∑ a, p a * (u a * ψ a)
    set I := ∑ a, p a * (ψ a * ψ a)
    set M := ∑ a, p a * (u a * (ψ a * ψ a))
    have e : ∀ a, p a * (u a * (ψ a * ψ a) * 1 + 2 * u a * ψ a * (n * 0) + u a * (n * I) +
        ψ a * ψ a * (n * 0) + 2 * ψ a * (n * G) + n * M) =
        p a * (u a * (ψ a * ψ a)) + (n * I) * (p a * u a) + (2 * n * G) * (p a * ψ a) +
          (n * M) * p a := fun a => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hu, hψ]
    push_cast
    ring

-- Fourth moment `E[(Σ u)²(Σ ψ)²]` of centered sums over `n` actions.
private lemma mom4 (hp : ∑ a, p a = 1) {u ψ : A → ℝ} (hu : ∑ a, p a * u a = 0)
    (hψ : ∑ a, p a * ψ a = 0) (n : ℕ) :
    ∑ ω : Fin n → A, (∏ k, p (ω k)) * ((∑ k, u (ω k)) ^ 2 * (∑ k, ψ (ω k)) ^ 2) =
      n * ∑ a, p a * (u a ^ 2 * ψ a ^ 2) + n * (n - 1) *
        ((∑ a, p a * u a ^ 2) * (∑ a, p a * ψ a ^ 2) + 2 * (∑ a, p a * (u a * ψ a)) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_succ]
    simp only [sum_cons, sum_add_sq_mul_add_sq, mass hp, mom1 hp, ih]
    have h2ψ := mom2 hp ψ ψ n
    have h2u := mom2 hp u u n
    have h2 := mom2 hp u ψ n
    simp only [hu, hψ, mul_zero, add_zero] at h2ψ h2u h2
    have h2ψ' : ∑ ω : Fin n → A, (∏ k, p (ω k)) * (∑ k, ψ (ω k)) ^ 2 =
        n * ∑ a, p a * ψ a ^ 2 := by simpa only [← sq] using h2ψ
    have h2u' : ∑ ω : Fin n → A, (∏ k, p (ω k)) * (∑ k, u (ω k)) ^ 2 =
        n * ∑ a, p a * u a ^ 2 := by simpa only [← sq] using h2u
    rw [h2ψ', h2u', h2, hu, hψ]
    set K1 := ∑ ω : Fin n → A, (∏ k, p (ω k)) * ((∑ k, u (ω k)) * (∑ k, ψ (ω k)) ^ 2)
    set K2 := ∑ ω : Fin n → A, (∏ k, p (ω k)) * ((∑ k, u (ω k)) ^ 2 * ∑ k, ψ (ω k))
    set G := ∑ a, p a * (u a * ψ a)
    set I := ∑ a, p a * ψ a ^ 2
    set S := ∑ a, p a * u a ^ 2
    set M := ∑ a, p a * (u a ^ 2 * ψ a ^ 2)
    set Q := n * M + n * (n - 1) * (S * I + 2 * G ^ 2)
    have e : ∀ a, p a * (u a ^ 2 * ψ a ^ 2 * 1 + 2 * u a ^ 2 * ψ a * (n * 0) +
        u a ^ 2 * (n * I) + 2 * u a * ψ a ^ 2 * (n * 0) + 4 * u a * ψ a * (n * G) +
        2 * u a * K1 + ψ a ^ 2 * (n * S) + 2 * ψ a * K2 + Q) =
        p a * (u a ^ 2 * ψ a ^ 2) + (n * I) * (p a * u a ^ 2) + (4 * n * G) * (p a * (u a * ψ a))
          + (2 * K1) * (p a * u a) + (n * S) * (p a * ψ a ^ 2) + (2 * K2) * (p a * ψ a) +
          Q * p a := fun a => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hu, hψ]
    push_cast
    ring

-- Linearity of a weighted sum in two functions.
private lemma sum_lin2 {Ω : Type*} [Fintype Ω] (w X Y : Ω → ℝ) (α β : ℝ) :
    ∑ ω, w ω * (α * Y ω + β * (X ω * Y ω)) = α * ∑ ω, w ω * Y ω + β * ∑ ω, w ω * (X ω * Y ω) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

-- The square of `α Y + β X Y` under a weight.
private lemma sum_sq_lin2 {Ω : Type*} [Fintype Ω] (w X Y : Ω → ℝ) (α β : ℝ) :
    ∑ ω, w ω * (α * Y ω + β * (X ω * Y ω)) ^ 2 =
      α ^ 2 * ∑ ω, w ω * Y ω ^ 2 + 2 * α * β * ∑ ω, w ω * (X ω * Y ω ^ 2) +
        β ^ 2 * ∑ ω, w ω * (X ω ^ 2 * Y ω ^ 2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

omit [Fintype A] in
-- With `u = v - v̄`, the score estimate is `(J - b) Σ ψ + (c T / n)(Σ u)(Σ ψ)`.
private lemma scoreEstimate_eq (p : A → ℝ) [Fintype A] (T c d b : ℝ) (v ψ : A → ℝ) {n : ℕ}
    (hn : n ≠ 0) (ω : Fin n → A) :
    scoreEstimate T c d b v ψ n ω =
      (c * T * ∑ a, p a * v a + d - b) * ∑ k, ψ (ω k) +
        c * T / n * ((∑ k, (v (ω k) - ∑ a, p a * v a)) * ∑ k, ψ (ω k)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  unfold scoreEstimate
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

-- The centered velocities have weighted sum zero.
private lemma sum_centered (hp : ∑ a, p a = 1) (v : A → ℝ) :
    ∑ a, p a * (v a - ∑ a, p a * v a) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, sub_self]

-- The centered velocities have the same weighted product with a centered score.
private lemma sum_centered_mul {ψ : A → ℝ} (hψ : ∑ a, p a * ψ a = 0) (v : A → ℝ) :
    ∑ a, p a * ((v a - ∑ a, p a * v a) * ψ a) = ∑ a, p a * v a * ψ a := by
  have h : ∀ a, p a * ((v a - ∑ a, p a * v a) * ψ a) =
      p a * v a * ψ a - (∑ a, p a * v a) * (p a * ψ a) := fun a => by ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hψ, mul_zero, sub_zero]

/-- **For $n \ge 1$ actions drawn independently from a law that does not depend on the position, a
linear reward of the position after the time $T$ and scores of mean zero, the score-function
estimate with any baseline and the estimate that credits every action with its own change have the
same expectation: $T$ times the slope of the reward times the mean of the velocity times the
score.** Let $A$ be a finite set of actions, $p(a)$ real weights with $\sum_a p(a) = 1$ (a
probability law on $A$ when they are nonnegative), and $v(a)$ and $\psi(a)$ real numbers, the
velocity and the score of the action $a$, with $\sum_a p(a)\, \psi(a) = 0$. Let $T$, $c$ and $d$ be
real numbers and $n \ge 1$. The $n$ actions $a_1, \dots, a_n$ are drawn independently from $p$, with
a law that does not depend on the position: the sequence $(a_1, \dots, a_n)$ has the weight
$\prod_k p(a_k)$, and $\mathbb{E}$ and $\mathrm{Var}$ are taken under these weights. After the time
$T$ the position is $x = \frac{T}{n} \sum_k v(a_k)$ and the reward is the linear function $c x + d$.
Put $\bar v = \sum_a p(a)\, v(a)$, $g = \sum_a p(a)\, v(a)\, \psi(a)$ and $J = c T \bar v + d$, the
mean reward. For a real baseline $b$ let $G_b = (c x + d - b) \sum_k \psi(a_k)$ and let
$L = \frac{c T}{n} \sum_k (v(a_k) - \bar v)\, \psi(a_k)$. Then

1. $\mathbb{E}\, G_b = c T g$ for every real $b$;
2. $\mathbb{E}\, L = c T g$.

Source: derived here. -/
theorem means_of_estimates {p : A → ℝ} (hp : ∑ a, p a = 1) {ψ : A → ℝ}
    (hψ : ∑ a, p a * ψ a = 0) (T c d : ℝ) (v : A → ℝ) {n : ℕ} (hn : n ≠ 0) :
    (∀ b, expectation (fun ω : Fin n → A ↦ ∏ k, p (ω k)) (scoreEstimate T c d b v ψ n) =
      c * T * ∑ a, p a * v a * ψ a) ∧
    expectation (fun ω : Fin n → A ↦ ∏ k, p (ω k)) (localEstimate T c p v ψ n) =
      c * T * ∑ a, p a * v a * ψ a := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hu := sum_centered hp v
  have hg := sum_centered_mul hψ v
  constructor
  · intro b
    unfold expectation
    simp only [scoreEstimate_eq p T c d b v ψ hn, sum_lin2]
    have h1 := mom1 hp ψ n
    have h2 := mom2 hp (fun a => v a - ∑ a, p a * v a) ψ n
    beta_reduce at h2
    rw [h1, h2, hu, hψ, hg]
    field_simp
    ring
  · unfold expectation localEstimate
    have h1 := mom1 hp (fun a => (v a - ∑ a, p a * v a) * ψ a) n
    beta_reduce at h1
    have e : ∀ ω : Fin n → A, (∏ k, p (ω k)) * (c * T / n *
        ∑ k, (v (ω k) - ∑ a, p a * v a) * ψ (ω k)) =
        c * T / n * ((∏ k, p (ω k)) * ∑ k, (v (ω k) - ∑ a, p a * v a) * ψ (ω k)) :=
      fun ω => by ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, ← Finset.mul_sum, h1, hg]
    field_simp

/-- **For a family of probability laws on a finite set, indexed by a real number, whose masses are
positive and differentiable at a parameter $\theta$, the score at $\theta$ has mean zero, and the
derivative at $\theta$ of the mean reward is the mean of the reward times the score.** Let $A$ be a
finite set and $\theta \mapsto p_\theta$ a family of probability laws on $A$ indexed by a real
number. Let $\theta$ be a parameter at which $p_\theta(a) > 0$ and $\theta' \mapsto p_{\theta'}(a)$
is differentiable, for every $a \in A$, and let $\psi(a)$ be the derivative of
$\theta' \mapsto \log p_{\theta'}(a)$ at $\theta$, with the natural logarithm. For real numbers $T$,
$c$, $d$ and $v : A \to \mathbb{R}$, let $J(\theta') = c T \sum_a p_{\theta'}(a)\, v(a) + d$. Then

1. $\sum_a p_\theta(a)\, \psi(a) = 0$;
2. $J$ has at $\theta$ the derivative $c T \sum_a p_\theta(a)\, v(a)\, \psi(a)$.

Source: derived here. Item 2 also follows from the policy gradient theorem, applied to a process
with one state, the discount $0$, the rewards $c T v(a) + d$ and the parameter $\theta$, together
with item 1 (not formalized): [R. S. Sutton, D. McAllester, S. Singh and Y. Mansour, *Policy
gradient methods for reinforcement learning with function approximation*, NIPS 1999 (Theorem
1)][sutton1999policy] (not read; unverified); [A. Agarwal, N. Jiang, S. M. Kakade and W. Sun,
*Reinforcement Learning: Theory and Algorithms*, monograph draft (rltheorybook.github.io) (Section
9.1)][agarwal-rltheorybook] (not read; unverified). -/
theorem derivative_of_mean_reward (q : ℝ → PMF A) {θ : ℝ} (hpos : ∀ a, 0 < q θ a)
    (hdiff : ∀ a, DifferentiableAt ℝ (fun θ' ↦ (q θ' a).toReal) θ) (T c d : ℝ) (v : A → ℝ) :
    let ψ : A → ℝ := fun a ↦ deriv (fun θ' ↦ Real.log (q θ' a).toReal) θ
    ∑ a, (q θ a).toReal * ψ a = 0 ∧
    HasDerivAt (fun θ' ↦ c * T * ∑ a, (q θ' a).toReal * v a + d)
      (c * T * ∑ a, (q θ a).toReal * v a * ψ a) θ := by
  dsimp only
  have h0 := PMF.sum_toReal_smul_gradient_log_eq_zero q hpos hdiff
  have hd := (PMF.hasGradientAt_sum_toReal_mul q v hpos hdiff).hasDerivAt'
  simp only [gradient_eq_deriv', smul_eq_mul] at h0 hd
  refine ⟨h0, ?_⟩
  convert (hd.const_mul (c * T)).add_const d using 1

/-- **For $n \ge 1$ actions drawn independently from a law that does not depend on the position, a
linear reward of the position after the time $T$ and scores of mean zero, the variance of the
score-function estimate with a baseline $b$ is $n$ times the mean square of the scores times the
square of the difference between $b$ and the mean reward, plus terms that are bounded in $n$.** Let
$A$ be a finite set of actions, $p(a)$ real weights with $\sum_a p(a) = 1$ (a probability law on $A$
when they are nonnegative), and $v(a)$ and $\psi(a)$ real numbers, the velocity and the score of the
action $a$, with $\sum_a p(a)\, \psi(a) = 0$. Let $T$, $c$ and $d$ be real numbers and $n \ge 1$.
The $n$ actions $a_1, \dots, a_n$ are drawn independently from $p$, with a law that does not depend
on the position: the sequence $(a_1, \dots, a_n)$ has the weight $\prod_k p(a_k)$, and $\mathbb{E}$
and $\mathrm{Var}$ are taken under these weights. After the time $T$ the position is
$x = \frac{T}{n} \sum_k v(a_k)$ and the reward is the linear function $c x + d$. Put
$\bar v = \sum_a p(a)\, v(a)$, $g = \sum_a p(a)\, v(a)\, \psi(a)$ and $J = c T \bar v + d$, the mean
reward. Put $I = \sum_a p(a)\, \psi(a)^2$, $s^2 = \sum_a p(a) (v(a) - \bar v)^2$,
$m_3 = \sum_a p(a) (v(a) - \bar v)\, \psi(a)^2$ and $m_4 = \sum_a p(a) (v(a) - \bar v)^2 \psi(a)^2$.
For a real baseline $b$ the estimate $G_b = (c x + d - b) \sum_k \psi(a_k)$ has the variance

$$\mathrm{Var}\, G_b = (J - b)^2 n I + 2 (J - b)\, c T m_3
{} + c^2 T^2 \Bigl(\frac{m_4}{n} + \Bigl(1 - \frac{1}{n}\Bigr) (s^2 I + 2 g^2) - g^2\Bigr).$$

Source: derived here. For nonnegative weights, the variance is a quadratic function of $b$ because
$G_b$ is $(c x + d) \sum_k \psi(a_k)$ minus $b$ times the control $\sum_k \psi(a_k)$, of mean zero;
that a control variate gives such a quadratic is the variance display of Art B. Owen, *Monte Carlo
Theory, Methods and Examples*, 2013, chapter 8, §8.9, p. 29: equation (8.29) defines the estimator;
the following displays give its variance, optimal coefficient and correlation form of the minimum
(not read; unverified), applied to one draw of the $n$ actions (not formalized). For nonnegative
weights and $c = 0$, the formula $\mathrm{Var}\, G_b = n (d - b)^2 I$ also follows from the variance
of a Monte Carlo average, applied to the average of the $n$ values $(d - b) \psi(a_k)$ (not
formalized): C. P. Robert and G. Casella, *Monte Carlo Statistical Methods*, 2nd ed., Springer,
2004, §3.2 (not read; unverified). -/
theorem variance_of_score_estimate {p : A → ℝ} (hp : ∑ a, p a = 1) {ψ : A → ℝ}
    (hψ : ∑ a, p a * ψ a = 0) (T c d b : ℝ) (v : A → ℝ) {n : ℕ} (hn : n ≠ 0) :
    let vbar := ∑ a, p a * v a
    let J := c * T * vbar + d
    let g := ∑ a, p a * v a * ψ a
    let I := ∑ a, p a * ψ a ^ 2
    let s2 := ∑ a, p a * (v a - vbar) ^ 2
    let m3 := ∑ a, p a * (v a - vbar) * ψ a ^ 2
    let m4 := ∑ a, p a * (v a - vbar) ^ 2 * ψ a ^ 2
    variance (fun ω : Fin n → A ↦ ∏ k, p (ω k)) (scoreEstimate T c d b v ψ n) =
      (J - b) ^ 2 * n * I + 2 * (J - b) * (c * T) * m3 +
        (c * T) ^ 2 * (m4 / n + (1 - 1 / n) * (s2 * I + 2 * g ^ 2) - g ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hu := sum_centered hp v
  have hg := sum_centered_mul hψ v
  dsimp only
  rw [variance_eq_sub (mass hp n), (means_of_estimates hp hψ T c d v hn).1 b]
  unfold expectation
  simp only [scoreEstimate_eq p T c d b v ψ hn, sum_sq_lin2]
  have h2 := mom2 hp ψ ψ n
  simp only [hψ, mul_zero, add_zero] at h2
  have h2' : ∑ ω : Fin n → A, (∏ k, p (ω k)) * (∑ k, ψ (ω k)) ^ 2 =
      n * ∑ a, p a * ψ a ^ 2 := by simpa only [← sq] using h2
  have h3 := mom3 hp hu hψ n
  have h4 := mom4 hp hu hψ n
  beta_reduce at h3 h4
  rw [h2', h3, h4, hg]
  simp only [← mul_assoc]
  field_simp
  ring

-- A sequence `α n + B + D / n` for `n ≥ 1`: its quotient by `n`, its growth and its limit.
private lemma affine_asymptotics {V : ℕ → ℝ} {α B D : ℝ}
    (h : ∀ n : ℕ, n ≠ 0 → V n = α * n + B + D / n) :
    Tendsto (fun n ↦ V n / n) atTop (𝓝 α) ∧ (0 < α → Tendsto V atTop atTop) ∧
      (α = 0 → Tendsto V atTop (𝓝 B)) := by
  have hD := tendsto_const_div_atTop_nhds_zero_nat D
  have hB := tendsto_const_div_atTop_nhds_zero_nat B
  refine ⟨?_, fun hα ↦ ?_, fun hα ↦ ?_⟩
  · have hlim : Tendsto (fun n : ℕ ↦ α + B / n + D / n / n) atTop (𝓝 α) := by
      simpa using (tendsto_const_nhds.add hB).add (hD.div_atTop tendsto_natCast_atTop_atTop)
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [h n hn]
    field_simp
  · have hlim : Tendsto (fun n : ℕ ↦ α * n + (B + D / n)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop hα).atTop_add
        (by simpa using tendsto_const_nhds.add hD)
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [h n hn]
    ring
  · have hlim : Tendsto (fun n : ℕ ↦ B + D / n) atTop (𝓝 B) := by
      simpa using tendsto_const_nhds.add hD
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [h n hn, hα]
    ring

/-- **For $n \ge 1$ actions drawn independently from a law that does not depend on the position, a
linear reward of the position after the time $T$ and scores of mean zero, the variance of the
score-function estimate grows linearly in $n$ when the baseline differs from the mean reward and the
scores have a positive mean square, and has a finite limit when the baseline is the mean reward.**
Let $A$ be a finite set of actions, $p(a)$ real weights with $\sum_a p(a) = 1$ (a probability law on
$A$ when they are nonnegative), and $v(a)$ and $\psi(a)$ real numbers with
$\sum_a p(a)\, \psi(a) = 0$. Let $T$, $c$, $d$ and $b$ be real numbers. For $n \ge 1$, the $n$
actions $a_1, \dots, a_n$ are drawn independently from $p$, with the weight $\prod_k p(a_k)$; the
position after the time $T$ is $x = \frac{T}{n} \sum_k v(a_k)$, the reward is $c x + d$, and $V_n$
is the variance of $G_b = (c x + d - b) \sum_k \psi(a_k)$ under these weights. Put
$\bar v = \sum_a p(a)\, v(a)$, $J = c T \bar v + d$, $g = \sum_a p(a)\, v(a)\, \psi(a)$,
$I = \sum_a p(a)\, \psi(a)^2$ and $s^2 = \sum_a p(a) (v(a) - \bar v)^2$. Then, as $n \to \infty$,

1. $V_n / n \to (J - b)^2 I$;
2. if $b \ne J$ and $I > 0$, then $V_n \to \infty$;
3. if $b = J$, then $V_n \to c^2 T^2 (s^2 I + g^2)$;
4. if $c T \ne 0$, $s^2 > 0$ and $I > 0$, then $c^2 T^2 (s^2 I + g^2) > 0$.

Source: that the variance of likelihood-ratio estimates grows without bound as the time step goes to
$0$ is a subject of R. Munos, *Policy Gradient in Continuous Time*, Journal of Machine Learning
Research 7, 2006 (not read; unverified); for nonnegative weights, item 2 is this growth in the
present example, with the time step $T/n$. Derived here: the rate of item 1, items 3 and 4, and the
proofs. -/
theorem variance_growth {p : A → ℝ} (hp : ∑ a, p a = 1) {ψ : A → ℝ}
    (hψ : ∑ a, p a * ψ a = 0) (T c d b : ℝ) (v : A → ℝ) :
    let vbar := ∑ a, p a * v a
    let J := c * T * vbar + d
    let g := ∑ a, p a * v a * ψ a
    let I := ∑ a, p a * ψ a ^ 2
    let s2 := ∑ a, p a * (v a - vbar) ^ 2
    let V : ℕ → ℝ := fun n ↦
      variance (fun ω : Fin n → A ↦ ∏ k, p (ω k)) (scoreEstimate T c d b v ψ n)
    Tendsto (fun n ↦ V n / n) atTop (𝓝 ((J - b) ^ 2 * I)) ∧
    (b ≠ J → 0 < I → Tendsto V atTop atTop) ∧
    (b = J → Tendsto V atTop (𝓝 ((c * T) ^ 2 * (s2 * I + g ^ 2)))) ∧
    (c * T ≠ 0 → 0 < s2 → 0 < I → 0 < (c * T) ^ 2 * (s2 * I + g ^ 2)) := by
  intro vbar J g I s2 V
  set m3 := ∑ a, p a * (v a - vbar) * ψ a ^ 2
  set m4 := ∑ a, p a * (v a - vbar) ^ 2 * ψ a ^ 2
  have key : ∀ n : ℕ, n ≠ 0 → V n = (J - b) ^ 2 * I * n +
      (2 * (J - b) * (c * T) * m3 + (c * T) ^ 2 * (s2 * I + g ^ 2)) +
        (c * T) ^ 2 * (m4 - (s2 * I + 2 * g ^ 2)) / n := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have h := variance_of_score_estimate hp hψ T c d b v hn
    simp only [V]
    rw [h]
    field_simp
    ring
  obtain ⟨h1, h2, h3⟩ := affine_asymptotics key
  refine ⟨h1, fun hb hI ↦ h2 ?_, fun hb ↦ ?_, fun hcT hs hI ↦ ?_⟩
  · have : J - b ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
    positivity
  · have h := h3 (by rw [hb, sub_self]; ring)
    simpa [hb] using h
  · have : 0 < s2 * I := mul_pos hs hI
    positivity

/-- **For $n \ge 1$ actions drawn independently from a law that does not depend on the position, a
linear reward of the position after the time $T$ and scores of mean zero, the variance of the
estimate that credits every action with its own change is a constant divided by $n$, and tends to
$0$ as $n \to \infty$.** Let $A$ be a finite set of actions, $p(a)$ real weights with
$\sum_a p(a) = 1$ (a probability law on $A$ when they are nonnegative), and $v(a)$ and $\psi(a)$
real numbers with $\sum_a p(a)\, \psi(a) = 0$. Let $T$ and $c$ be real numbers, and put
$\bar v = \sum_a p(a)\, v(a)$, $g = \sum_a p(a)\, v(a)\, \psi(a)$ and
$m_4 = \sum_a p(a) (v(a) - \bar v)^2 \psi(a)^2$. For $n \ge 1$, the $n$ actions $a_1, \dots, a_n$
are drawn independently from $p$, with the weight $\prod_k p(a_k)$, and
$L_n = \frac{c T}{n} \sum_k (v(a_k) - \bar v)\, \psi(a_k)$. Then

1. $\mathrm{Var}\, L_n = c^2 T^2 (m_4 - g^2)/n$ for every $n \ge 1$;
2. $\mathrm{Var}\, L_n \to 0$ as $n \to \infty$.

Source: derived here, except that, for nonnegative weights, item 2 is in the present example another
subject of R. Munos, *Policy Gradient in Continuous Time*, Journal of Machine Learning Research 7,
2006 (not read; unverified): an estimate along the path that converges to the gradient as the time
step, here $T/n$, goes to $0$. For nonnegative weights, item 1 also follows from the variance of a
Monte Carlo average, applied to the average of the $n$ values $(v(a_k) - \bar v)\, \psi(a_k)$, whose
common variance under $p$ is $m_4 - g^2$ (not formalized): C. P. Robert and G. Casella, *Monte Carlo
Statistical Methods*, 2nd ed., Springer, 2004, §3.2 (not read; unverified). -/
theorem variance_of_local_estimate {p : A → ℝ} (hp : ∑ a, p a = 1) {ψ : A → ℝ}
    (hψ : ∑ a, p a * ψ a = 0) (T c : ℝ) (v : A → ℝ) :
    let vbar := ∑ a, p a * v a
    let g := ∑ a, p a * v a * ψ a
    let m4 := ∑ a, p a * (v a - vbar) ^ 2 * ψ a ^ 2
    (∀ n : ℕ, n ≠ 0 → variance (fun ω : Fin n → A ↦ ∏ k, p (ω k)) (localEstimate T c p v ψ n) =
      (c * T) ^ 2 * (m4 - g ^ 2) / n) ∧
    Tendsto (fun n : ℕ ↦
      variance (fun ω : Fin n → A ↦ ∏ k, p (ω k)) (localEstimate T c p v ψ n)) atTop (𝓝 0) := by
  have hg := sum_centered_mul hψ v
  dsimp only
  have key : ∀ n : ℕ, n ≠ 0 → variance (fun ω : Fin n → A ↦ ∏ k, p (ω k))
      (localEstimate T c p v ψ n) = (c * T) ^ 2 *
        (∑ a, p a * (v a - ∑ a, p a * v a) ^ 2 * ψ a ^ 2 - (∑ a, p a * v a * ψ a) ^ 2) / n := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [variance_eq_sub (mass hp n), (means_of_estimates hp hψ T c 0 v hn).2]
    unfold expectation localEstimate
    have h2 := mom2 hp (fun a => (v a - ∑ a, p a * v a) * ψ a)
      (fun a => (v a - ∑ a, p a * v a) * ψ a) n
    beta_reduce at h2
    have e : ∀ ω : Fin n → A, (∏ k, p (ω k)) * (c * T / n *
        ∑ k, (v (ω k) - ∑ a, p a * v a) * ψ (ω k)) ^ 2 =
        (c * T / n) ^ 2 * ((∏ k, p (ω k)) * ((∑ k, (v (ω k) - ∑ a, p a * v a) * ψ (ω k)) *
          ∑ k, (v (ω k) - ∑ a, p a * v a) * ψ (ω k))) := fun ω => by ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, ← Finset.mul_sum, h2, hg]
    have e2 : ∀ a, p a * ((v a - ∑ a, p a * v a) * ψ a * ((v a - ∑ a, p a * v a) * ψ a)) =
        p a * (v a - ∑ a, p a * v a) ^ 2 * ψ a ^ 2 := fun a => by ring
    simp only [e2]
    field_simp
    ring
  refine ⟨key, ?_⟩
  refine (tendsto_const_div_atTop_nhds_zero_nat ((c * T) ^ 2 *
    (∑ a, p a * (v a - ∑ a, p a * v a) ^ 2 * ψ a ^ 2 - (∑ a, p a * v a * ψ a) ^ 2))).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [key n hn]

/-- **For $n \ge 1$ actions drawn independently from a law that does not depend on the position, a
linear reward of the position after the time $T$ and scores of mean zero with a positive mean
square, exactly one baseline minimizes the variance of the score-function estimate over all real
baselines, and it tends to the mean reward as $n \to \infty$.** Let $A$ be a finite set of actions,
$p(a)$ real weights with $\sum_a p(a) = 1$ (a probability law on $A$ when they are nonnegative), and
$v(a)$ and $\psi(a)$ real numbers with $\sum_a p(a)\, \psi(a) = 0$ and
$I = \sum_a p(a)\, \psi(a)^2 > 0$. Let $T$, $c$ and $d$ be real numbers, and put
$\bar v = \sum_a p(a)\, v(a)$, $J = c T \bar v + d$ and
$m_3 = \sum_a p(a) (v(a) - \bar v)\, \psi(a)^2$. For $n \ge 1$, the $n$ actions $a_1, \dots, a_n$
are drawn independently from $p$, with the weight $\prod_k p(a_k)$; the position after the time $T$
is $x = \frac{T}{n} \sum_k v(a_k)$, and for a real baseline $b$ let $V_n(b)$ be the variance of
$G_b = (c x + d - b) \sum_k \psi(a_k)$ under these weights. Then

1. for every $n \ge 1$, a real number $b_0$ satisfies $V_n(b_0) \le V_n(b)$ for every real $b$
   exactly when $b_0 = J + c T m_3/(n I)$;
2. $J + c T m_3/(n I) \to J$ as $n \to \infty$.

Source: derived here. For nonnegative weights, item 1 also follows from the optimal coefficient of a
control variate, applied to one draw of the $n$ actions with the target $(c x + d) \sum_k \psi(a_k)$
and the control $\sum_k \psi(a_k)$, of mean zero (not formalized): Art B. Owen, *Monte Carlo Theory,
Methods and Examples*, 2013, chapter 8, §8.9, p. 29: equation (8.29) defines the estimator; the
following displays give its variance, optimal coefficient and correlation form of the minimum (not
read; unverified). -/
theorem best_baseline {p : A → ℝ} (hp : ∑ a, p a = 1) {ψ : A → ℝ}
    (hψ : ∑ a, p a * ψ a = 0) (T c d : ℝ) (v : A → ℝ) (hI : 0 < ∑ a, p a * ψ a ^ 2) :
    let vbar := ∑ a, p a * v a
    let J := c * T * vbar + d
    let I := ∑ a, p a * ψ a ^ 2
    let m3 := ∑ a, p a * (v a - vbar) * ψ a ^ 2
    (∀ n : ℕ, n ≠ 0 → ∀ b₀, IsMinOn (fun b ↦ variance (fun ω : Fin n → A ↦ ∏ k, p (ω k))
      (scoreEstimate T c d b v ψ n)) Set.univ b₀ ↔ b₀ = J + c * T * m3 / (n * I)) ∧
    Tendsto (fun n : ℕ ↦ J + c * T * m3 / (n * I)) atTop (𝓝 J) := by
  intro vbar J I m3
  refine ⟨fun n hn b₀ ↦ ?_, ?_⟩
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    set g := ∑ a, p a * v a * ψ a
    set s2 := ∑ a, p a * (v a - vbar) ^ 2
    set m4 := ∑ a, p a * (v a - vbar) ^ 2 * ψ a ^ 2
    set C := (c * T) ^ 2 * (m4 / n + (1 - 1 / n) * (s2 * I + 2 * g ^ 2) - g ^ 2)
    have hnI : 0 < n * I := mul_pos hn' hI
    have key : ∀ b, variance (fun ω : Fin n → A ↦ ∏ k, p (ω k)) (scoreEstimate T c d b v ψ n) =
        n * I * (b - (J + c * T * m3 / (n * I))) ^ 2 + (C - (c * T * m3) ^ 2 / (n * I)) := by
      intro b
      have h := variance_of_score_estimate hp hψ T c d b v hn
      rw [h]
      simp only [C, m4, s2, g, m3, I, J, vbar]
      field_simp
      ring
    rw [isMinOn_univ_iff]
    simp only [key]
    constructor
    · intro hmin
      have h := hmin (J + c * T * m3 / (n * I))
      have hz : ((J + c * T * m3 / (n * I)) - (J + c * T * m3 / (n * I))) ^ 2 = 0 := by ring
      rw [hz, mul_zero, zero_add] at h
      have h0 : (b₀ - (J + c * T * m3 / (n * I))) ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hnI) (sq_nonneg _)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
    · rintro rfl b
      have hz : ((J + c * T * m3 / (n * I)) - (J + c * T * m3 / (n * I))) ^ 2 = 0 := by ring
      rw [hz, mul_zero, zero_add]
      have := mul_nonneg hnI.le (sq_nonneg (b - (J + c * T * m3 / (n * I))))
      linarith
  · have h : Tendsto (fun n : ℕ ↦ J + c * T * m3 / I / n) atTop (𝓝 J) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (c * T * m3 / I))
    refine h.congr fun n ↦ ?_
    rw [div_div, mul_comm I]

end Cslib.Algorithms.Lean.MarkovDecision.ScoreGradientTimeStep
