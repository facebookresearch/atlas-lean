/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The mistakes of sampled policy gradient on a problem with one right answer

One problem has one right answer `a` among the answers of a finite type `Y`. The policy samples an
answer from the softmax `π_θ` of its logits `θ`, a checker gives the reward `1` to the right answer
and `0` to the others, and the policy takes one step of policy gradient without baseline:
`θ ↦ θ + η r(y) (e_y - π_θ)` after the answer `y` (`step`). A wrong answer has reward `0`, so it
changes nothing: the policy depends only on the number of right answers so far. Let `J = π_θ(a)`
and `x = J / (1 - J)` be the odds of the right answer (`odds`), `x₀` at the start, and let `W(θ, T)`
be the expected number of wrong answers in `T` attempts (`mistakes`), defined by the recursion
`W(θ, 0) = 0` and `W(θ, T + 1) = ∑_y π_θ(y) (1{y ≠ a} + W(θ^y, T))` over all answers. Let `θ_j` be
the logits after `j` right answers and `J_j`, `x_j` the probability and the odds of the right
answer there. Without a wrong answer `J = 1`, the odds are `0` by the convention of division by
`0`, and `W = 0`: every statement holds.

* `odds_step`: for `η ≥ 0`, a wrong answer leaves the logits unchanged, and a right one multiplies
  the odds by a factor between `e^{η(1 - J)}` and `e^{2η(1 - J)}`; in particular the new odds are at
  least `x + η x / (1 + x)`.
* `mistakes_le`: for every real `η`, `W(θ₀, T) ≤ ∑_{j < T} (1 - J_j)/J_j`: all the time is spent
  waiting for right answers. For every step `η > 0`,
  `W(θ₀, T) ≤ (1/x₀)/(1 - e^{-η/2}) + 1 + (2/η) log(1 + η T / 2)`, with `1/x₀ = (1 - J₀)/J₀`: for a
  fixed step `η > 0` this is at most of the order of `1 + 1/x₀ + log(1 + T)`.
* `mistakes_ge`: for every step size, `W(θ₀, T) ≥ (1/x₀)(1 - (1 - J₀)^T)`, so
  `W(θ₀, T) ≥ (1 - 1/e)/x₀` once `T J₀ ≥ 1`: no step size does better than a constant times `1/x₀`
  once `T ≥ 1/J₀`.

 When at least one wrong answer exists, the upper bound uses `1 - J = 1/(1 + x)`; otherwise `W = 0`
 directly. While `x_j < 1`, `x_{j+1} ≥ x_j e^{η/2}`, a geometric sum of the inverse odds; once
 `x_j ≥ 1`, `x_{j+1} ≥ x_j + η/2`, a harmonic sum.

## References

* J. Mei, Z. Zhong, B. Dai, A. Agarwal, Cs. Szepesvári and D. Schuurmans, *Stochastic Gradient
  Succeeds for Bandits*, ICML 2023 (PMLR 202), Algorithm 1, Theorem 5.5 and Assumption 2.1 (not
  read; unverified).
-/

@[expose] public section

open Finset Real

namespace Cslib.MachineLearning.VerifiableRewards.SampledGradientMistakes

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ### The update and the expected number of wrong answers -/

/-- **One step of sampled softmax policy gradient without a baseline, for one right answer.** Let
$Y$ be a finite set of answers with a right answer $a$, and let $\theta : Y \to \mathbb{R}$ be
logits, with the softmax policy $\pi_\theta(z) = e^{\theta(z)} / \sum_{z'} e^{\theta(z')}$. For a
real step $\eta$ and an answer $y$, with the reward $r(y) = 1$ if $y = a$ and $0$ otherwise, the new
logits are $\theta^y(z) = \theta(z) + \eta\, r(y) \bigl(\mathbf{1}\{z = y\} - \pi_\theta(z)\bigr)$.

Source: the stochastic gradient bandit update, Algorithm 1 of J. Mei, Z. Zhong, B. Dai, A. Agarwal,
Cs. Szepesvári and D. Schuurmans, *Stochastic Gradient Succeeds for Bandits*, ICML 2023 (PMLR 202)
(not read; unverified), here with the reward of one right answer. -/
noncomputable def step (η : ℝ) (a y : Y) (θ : Y → ℝ) : Y → ℝ :=
  fun z ↦ θ z + η * (if y = a then 1 else 0) * ((if z = y then 1 else 0) - softmax θ z)

/-- **Expected number of wrong answers of sampled softmax policy gradient.** Let $Y$ be a finite set
of answers with a right answer $a$, and let $\theta : Y \to \mathbb{R}$ be logits, with the softmax
policy $\pi_\theta(z) = e^{\theta(z)} / \sum_{z'} e^{\theta(z')}$. For a real step $\eta$, let
$\theta^y$ be the logits after the answer $y$ and one step of policy gradient without a baseline,
with the reward $1$ for $a$ and $0$ otherwise. The expected number of wrong answers in $T$ attempts
from $\theta$ is $W(\theta, 0) = 0$ and $W(\theta, T + 1) = \sum_y \pi_\theta(y) \bigl(\mathbf{1}\{y
\ne a\} + W(\theta^y, T)\bigr)$.

Source: introduced here. -/
noncomputable def mistakes (η : ℝ) (a : Y) : ℕ → (Y → ℝ) → ℝ
  | 0, _ => 0
  | T + 1, θ => ∑ y, softmax θ y * ((if y = a then 0 else 1) + mistakes η a T (step η a y θ))

/-- **Odds of the right answer under a softmax policy.** Let $Y$ be a finite set of answers with a
right answer $a$, and let $\theta : Y \to \mathbb{R}$ be logits, with the softmax policy
$\pi_\theta(z) = e^{\theta(z)} / \sum_{z'} e^{\theta(z')}$. With $J = \pi_\theta(a)$, the odds of
the right answer are $x = J / (1 - J)$, read as $0$ when $J = 1$.

Source: introduced here as notation. -/
noncomputable def odds (a : Y) (θ : Y → ℝ) : ℝ :=
  softmax θ a / (1 - softmax θ a)

/-! ### Basic facts -/

-- One step of the recursion: a wrong answer leaves the logits unchanged.
private theorem mistakes_succ (η : ℝ) (a : Y) (T : ℕ) (θ : Y → ℝ) :
    mistakes η a (T + 1) θ = (1 - softmax θ a) * (1 + mistakes η a T θ) +
      softmax θ a * mistakes η a T (step η a a θ) := by
  have hne : Nonempty Y := ⟨a⟩
  have hstep : ∀ y, y ≠ a → step η a y θ = θ := fun y hy ↦ by
    funext z; simp [step, hy]
  have hsum := sum_softmax θ
  rw [← add_sum_erase _ _ (mem_univ a)] at hsum
  rw [mistakes, ← add_sum_erase _ _ (mem_univ a)]
  have e : ∑ y ∈ univ.erase a, softmax θ y * ((if y = a then 0 else 1) +
      mistakes η a T (step η a y θ)) = (∑ y ∈ univ.erase a, softmax θ y) *
        (1 + mistakes η a T θ) := by
    rw [sum_mul]
    refine sum_congr rfl fun y hy ↦ ?_
    have hya := ne_of_mem_erase hy
    simp [hya, hstep y hya]
  rw [e]
  simp only [↓reduceIte, zero_add]
  have : ∑ y ∈ univ.erase a, softmax θ y = 1 - softmax θ a := by linarith
  rw [this]
  ring

-- The expected number of wrong answers is nonnegative.
private theorem mistakes_nonneg (η : ℝ) (a : Y) : ∀ T θ, 0 ≤ mistakes η a T θ := by
  have hne : Nonempty Y := ⟨a⟩
  intro T
  induction T with
  | zero => intro θ; simp [mistakes]
  | succ T ih =>
    intro θ
    rw [mistakes_succ]
    have h1 : 0 ≤ 1 - softmax θ a := by
      have := single_le_sum (fun y _ ↦ (softmax_pos θ y).le) (mem_univ a)
      rw [sum_softmax] at this; linarith
    have := (softmax_pos θ a).le
    have := ih θ
    have := ih (step η a a θ)
    positivity

omit [DecidableEq Y] in
-- The probability of the right answer is at most `1`.
private theorem softmax_le_one (a : Y) (θ : Y → ℝ) : softmax θ a ≤ 1 := by
  have hne : Nonempty Y := ⟨a⟩
  have := single_le_sum (fun y _ ↦ (softmax_pos θ y).le) (mem_univ a)
  rwa [sum_softmax] at this

-- The odds in terms of the weights: `e^{θ(a)} / ∑_{b ≠ a} e^{θ(b)}` (both are `0` without a wrong
-- answer), and `1 - J` in terms of the weights.
private theorem odds_eq (a : Y) (θ : Y → ℝ) :
    odds a θ = exp (θ a) / ∑ b ∈ univ.erase a, exp (θ b) ∧
    1 - softmax θ a = (∑ b ∈ univ.erase a, exp (θ b)) /
      (exp (θ a) + ∑ b ∈ univ.erase a, exp (θ b)) := by
  have hZ : ∑ b, exp (θ b) = exp (θ a) + ∑ b ∈ univ.erase a, exp (θ b) :=
    (add_sum_erase _ _ (mem_univ a)).symm
  have hZpos : 0 < exp (θ a) + ∑ b ∈ univ.erase a, exp (θ b) := by
    have := sum_nonneg fun b (_ : b ∈ univ.erase a) ↦ (exp_pos (θ b)).le
    linarith [exp_pos (θ a)]
  have h1 : 1 - softmax θ a = (∑ b ∈ univ.erase a, exp (θ b)) /
      (exp (θ a) + ∑ b ∈ univ.erase a, exp (θ b)) := by
    rw [softmax, hZ]
    field_simp
    ring
  refine ⟨?_, h1⟩
  rw [odds, h1, softmax, hZ, div_div_div_cancel_right₀ hZpos.ne']

/-! ### One right answer -/

/-- **With one right answer, no baseline and a step $\eta \ge 0$, a wrong answer changes nothing and
a right one multiplies the odds of the right answer by a factor between $e^{\eta(1 - J)}$ and
$e^{2\eta(1 - J)}$.** Let $Y$ be a finite set of answers with a right answer $a$. The softmax policy
of logits $\theta : Y \to \mathbb{R}$ gives the answer $y$ the probability $\pi_\theta(y) =
e^{\theta(y)}/\sum_z e^{\theta(z)}$. Let $J = \pi_\theta(a)$ and let $x = J/(1 - J)$ be the odds of
the right answer, with $x = 0$ when $J = 1$. After the answer $y$, one step of policy gradient
without baseline, with step $\eta$ and reward $r(y) = 1$ if $y = a$ and $0$ otherwise, gives the
logits $\theta^y = \theta + \eta\, r(y)\,(e_y - \pi_\theta)$, where $e_y$ is the indicator of $y$.
Let $\eta \ge 0$ and let $x'$ be the odds of the right answer for the logits $\theta^a$.

1. $\theta^y = \theta$ for every wrong answer $y$.
2. $x\, e^{\eta(1 - J)} \le x'$.
3. $x' \le x\, e^{2\eta(1 - J)}$.
4. $x + \eta x/(1 + x) \le x'$.

Source: derived here. The convergence of this update, Algorithm 1 of J. Mei, Z. Zhong, B. Dai, A.
Agarwal, Cs. Szepesvári and D. Schuurmans, *Stochastic Gradient Succeeds for Bandits*, ICML 2023
(PMLR 202) (not read; unverified), to an optimal policy on bandits, at the rate $O(1/t)$ for a small
enough constant step size, is proved there; their Theorem 5.5 (not read; unverified) gives an
$O(\log T)$ regret, a bound of the order of $\log T$ on the expected number of wrong answers, for a
specific small constant step size, with an implicit constant, under their Assumption 2.1 (not read;
unverified) that no two answers have the same reward, which fails here with three answers or
more. -/
theorem odds_step {η : ℝ} (hη : 0 ≤ η) (a : Y) (θ : Y → ℝ) :
    (∀ y, y ≠ a → step η a y θ = θ) ∧
    odds a θ * exp (η * (1 - softmax θ a)) ≤ odds a (step η a a θ) ∧
    odds a (step η a a θ) ≤ odds a θ * exp (2 * η * (1 - softmax θ a)) ∧
    odds a θ + η * odds a θ / (1 + odds a θ) ≤ odds a (step η a a θ) := by
  refine ⟨fun y hy ↦ by funext z; simp [step, hy], ?_⟩
  set J := softmax θ a with hJ
  set S := ∑ b ∈ univ.erase a, exp (θ b) with hS
  set S' := ∑ b ∈ univ.erase a, exp (step η a a θ b) with hS'
  obtain ⟨hx, h1J⟩ := odds_eq a θ
  obtain ⟨hx', -⟩ := odds_eq a (step η a a θ)
  have hθa : step η a a θ a = θ a + η * (1 - J) := by simp [step, hJ]
  have hθb : ∀ b ∈ univ.erase a, step η a a θ b = θ b - η * softmax θ b := fun b hb ↦ by
    simp [step, ne_of_mem_erase hb]; ring
  rcases (univ.erase a).eq_empty_or_nonempty with hE | hE
  · -- Without a wrong answer both odds vanish.
    have h0 : odds a θ = 0 := by rw [hx, hE, sum_empty, div_zero]
    have h0' : odds a (step η a a θ) = 0 := by rw [hx', hE, sum_empty, div_zero]
    simp [h0, h0']
  -- The wrong answers have probabilities at most `1 - J`.
  have hπb : ∀ b ∈ univ.erase a, softmax θ b ≤ 1 - J := by
    intro b hb
    have hne : Nonempty Y := ⟨a⟩
    have hsum := sum_softmax θ
    rw [← add_sum_erase _ _ (mem_univ a)] at hsum
    have := single_le_sum (fun y (_ : y ∈ univ.erase a) ↦ (softmax_pos θ y).le) hb
    linarith
  have hSpos : 0 < S := sum_pos (fun b _ ↦ exp_pos _) hE
  have hS'le : S' ≤ S := sum_le_sum fun b hb ↦ by
    rw [hθb b hb]
    have hne : Nonempty Y := ⟨a⟩
    exact exp_le_exp.2 (by nlinarith [(softmax_pos θ b).le])
  have hS'ge : exp (-(η * (1 - J))) * S ≤ S' := by
    rw [mul_sum]
    refine sum_le_sum fun b hb ↦ ?_
    rw [hθb b hb, ← exp_add]
    exact exp_le_exp.2 (by nlinarith [hπb b hb])
  have hS'pos : 0 < S' := lt_of_lt_of_le (mul_pos (exp_pos _) hSpos) hS'ge
  have hx'eq : odds a (step η a a θ) = exp (θ a) * exp (η * (1 - J)) / S' := by
    rw [hx', hθa, exp_add]
  have h2 : odds a θ * exp (η * (1 - J)) ≤ odds a (step η a a θ) := by
    rw [hx'eq, hx, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hS'pos hS'le
  refine ⟨h2, ?_, ?_⟩
  · rw [hx'eq, hx]
    calc exp (θ a) * exp (η * (1 - J)) / S'
        ≤ exp (θ a) * exp (η * (1 - J)) / (exp (-(η * (1 - J))) * S) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hS'ge
      _ = exp (θ a) / S * exp (2 * η * (1 - J)) := by
          rw [show 2 * η * (1 - J) = η * (1 - J) - -(η * (1 - J)) by ring, exp_sub]
          field_simp
  · -- `1 - J = 1 / (1 + x)` and `e^t ≥ 1 + t`.
    have hxpos : 0 ≤ odds a θ := by rw [hx]; positivity
    have h1J' : 1 - J = 1 / (1 + odds a θ) := by
      rw [h1J, hx]
      field_simp
      ring
    have hexp := add_one_le_exp (η * (1 - J))
    calc odds a θ + η * odds a θ / (1 + odds a θ)
        = odds a θ * (η * (1 - J) + 1) := by rw [h1J']; field_simp; ring
      _ ≤ odds a θ * exp (η * (1 - J)) := mul_le_mul_of_nonneg_left hexp hxpos
      _ ≤ odds a (step η a a θ) := h2

-- After a right answer the odds are at least `x e^{η / (1 + x)}`.
private theorem odds_step_ge {η : ℝ} (hη : 0 ≤ η) (a : Y) (θ : Y → ℝ) :
    odds a θ * exp (η / (1 + odds a θ)) ≤ odds a (step η a a θ) := by
  obtain ⟨hx, h1J⟩ := odds_eq a θ
  rcases (univ.erase a).eq_empty_or_nonempty with hE | hE
  · have h0 : odds a θ = 0 := by rw [hx, hE, sum_empty, div_zero]
    obtain ⟨hx', -⟩ := odds_eq a (step η a a θ)
    have h0' : odds a (step η a a θ) = 0 := by rw [hx', hE, sum_empty, div_zero]
    simp [h0, h0']
  · have hSpos : 0 < ∑ b ∈ univ.erase a, exp (θ b) := sum_pos (fun b _ ↦ exp_pos _) hE
    have h1J' : 1 - softmax θ a = 1 / (1 + odds a θ) := by
      rw [h1J, hx]
      field_simp
      ring
    have := (odds_step hη a θ).2.1
    rwa [h1J', mul_one_div] at this

/-! ### Sums of inverse odds -/

-- `∑_{l < n} 1 / (1 + c l) ≤ 1 + (1/c) log (1 + c n)` for `c > 0`.
private theorem sum_harmonic_le {c : ℝ} (hc : 0 < c) :
    ∀ n : ℕ, ∑ l ∈ range n, 1 / (1 + c * l) ≤ 1 + 1 / c * log (1 + c * n) := by
  -- The sharper bound `1 + (1/c) log (1 + c n)` for `n + 1` terms.
  have key : ∀ n : ℕ, ∑ l ∈ range (n + 1), 1 / (1 + c * l) ≤ 1 + 1 / c * log (1 + c * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have hpos : 0 < 1 + c * n := by positivity
      have hpos' : 0 < 1 + c * (n + 1 : ℕ) := by positivity
      -- `log u ≥ 1 - 1/u` with `u = (1 + c (n + 1)) / (1 + c n)`.
      have hlog := one_sub_inv_le_log_of_pos (div_pos hpos' hpos)
      rw [log_div hpos'.ne' hpos.ne', inv_div] at hlog
      have e : 1 - (1 + c * n) / (1 + c * (n + 1 : ℕ)) = c / (1 + c * (n + 1 : ℕ)) := by
        field_simp; push_cast; ring
      rw [e] at hlog
      have : 1 / (1 + c * (n + 1 : ℕ)) ≤
          1 / c * (log (1 + c * (n + 1 : ℕ)) - log (1 + c * n)) := by
        rw [div_le_iff₀ hpos', mul_comm (1 / c), mul_assoc]
        rw [div_le_iff₀ hpos'] at hlog
        field_simp
        nlinarith
      push_cast at this ih ⊢
      linarith
  intro n
  rcases n with _ | n
  · simp
  · refine (key n).trans ?_
    have h1 : 0 < 1 + c * n := by positivity
    have : log (1 + c * n) ≤ log (1 + c * (n + 1 : ℕ)) :=
      log_le_log h1 (by push_cast; nlinarith)
    have := mul_le_mul_of_nonneg_left this (one_div_pos.2 hc).le
    linarith

-- For odds that grow by the factor `e^{η / (1 + x)}` at each step, the sum of the inverse odds
-- over `T` steps is at most `(1/x₀) / (1 - e^{-η/2}) + 1 + (2/η) log (1 + η T / 2)`.
private theorem sum_inv_le {η : ℝ} (hη : 0 < η) (x : ℕ → ℝ) (hx0 : 0 < x 0)
    (hstep : ∀ j, x j * exp (η / (1 + x j)) ≤ x (j + 1)) (T : ℕ) :
    ∑ j ∈ range T, (x j)⁻¹ ≤ (x 0)⁻¹ / (1 - exp (-(η / 2))) + 1 + 2 / η * log (1 + η * T / 2) := by
  set c := η / 2 with hc
  have hcpos : 0 < c := by positivity
  -- Positivity and growth.
  have hpos : ∀ j, 0 < x j := by
    intro j
    induction j with
    | zero => exact hx0
    | succ j ih => exact lt_of_lt_of_le (mul_pos ih (exp_pos _)) (hstep j)
  have hmono : ∀ j, x j ≤ x (j + 1) := fun j ↦
    le_trans (le_mul_of_one_le_right (hpos j).le (one_le_exp (by have := hpos j; positivity)))
      (hstep j)
  have hmono' : Monotone x := monotone_nat_of_le_succ hmono
  have hgeo : ∀ j, x j < 1 → x j * exp c ≤ x (j + 1) := by
    intro j hj
    refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (hpos j).le) (hstep j)
    rw [hc, div_le_div_iff₀ (by norm_num) (by linarith [hpos j])]
    nlinarith
  have harith : ∀ j, 1 ≤ x j → x j + c ≤ x (j + 1) := by
    intro j hj
    have h1 := add_one_le_exp (η / (1 + x j))
    have h2 : x j * (η / (1 + x j) + 1) ≤ x (j + 1) :=
      le_trans (mul_le_mul_of_nonneg_left h1 (hpos j).le) (hstep j)
    have h3 : c ≤ x j * (η / (1 + x j)) := by
      rw [hc, mul_div_assoc', le_div_iff₀ (by linarith)]
      nlinarith
    nlinarith
  -- The first time `k` (at most `T`) with odds at least `1`.
  have hex : ∃ j, 1 ≤ x j ∨ T ≤ j := ⟨T, Or.inr le_rfl⟩
  classical
  set k := Nat.find hex
  have hkT : k ≤ T := Nat.find_min' hex (Or.inr le_rfl)
  have hbefore : ∀ j < k, x j < 1 := fun j hj ↦ by
    have := Nat.find_min hex hj
    push Not at this
    exact this.1
  -- Before `k`: geometric growth.
  have hphase1 : ∀ j, x j < 1 → x 0 * exp (c * j) ≤ x j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : x j < 1 := lt_of_le_of_lt (hmono j) hj
      calc x 0 * exp (c * (j + 1 : ℕ)) = x 0 * exp (c * j) * exp c := by
            push_cast; rw [mul_add, mul_one, exp_add]; ring
        _ ≤ x j * exp c := mul_le_mul_of_nonneg_right (ih hj') (exp_pos _).le
        _ ≤ x (j + 1) := hgeo j hj'
  have hq : exp (-c) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hsum1 : ∑ j ∈ range k, (x j)⁻¹ ≤ (x 0)⁻¹ / (1 - exp (-c)) := by
    calc ∑ j ∈ range k, (x j)⁻¹ ≤ ∑ j ∈ range k, (x 0)⁻¹ * exp (-c) ^ j := by
          refine sum_le_sum fun j hj ↦ ?_
          have h := hphase1 j (hbefore j (mem_range.1 hj))
          have e : (x 0)⁻¹ * exp (-c) ^ j = (x 0 * exp (c * j))⁻¹ := by
            rw [← exp_nat_mul, mul_inv, ← exp_neg]; ring_nf
          rw [e]
          exact inv_anti₀ (by positivity) h
      _ = (x 0)⁻¹ * ∑ j ∈ range k, exp (-c) ^ j := by rw [mul_sum]
      _ ≤ (x 0)⁻¹ * (1 / (1 - exp (-c))) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hx0).le
          rw [range_eq_Ico]
          simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := k) (exp_pos (-c)).le hq
      _ = (x 0)⁻¹ / (1 - exp (-c)) := by ring
  -- From `k` on: arithmetic growth.
  have hT0 : (0 : ℝ) ≤ η * T / 2 := by positivity
  have hlog0 : 0 ≤ 2 / η * log (1 + η * T / 2) :=
    mul_nonneg (by positivity) (log_nonneg (by linarith))
  have hsum2 : ∑ j ∈ Ico k T, (x j)⁻¹ ≤ 1 + 2 / η * log (1 + η * T / 2) := by
    rcases eq_or_lt_of_le hkT with hkT' | hkT'
    · rw [hkT', Ico_self, sum_empty]; linarith
    · have hk1 : 1 ≤ x k := (Nat.find_spec hex).resolve_right (by omega)
      have hphase2 : ∀ m, 1 + c * m ≤ x (k + m) := by
        intro m
        induction m with
        | zero => simpa using hk1
        | succ m ih =>
          have hcm : 0 ≤ c * m := mul_nonneg hcpos.le (Nat.cast_nonneg m)
          have h1 : 1 ≤ x (k + m) := le_trans (by linarith) ih
          have := harith (k + m) h1
          push_cast
          rw [← add_assoc]
          linarith
      calc ∑ j ∈ Ico k T, (x j)⁻¹ = ∑ m ∈ range (T - k), (x (k + m))⁻¹ := sum_Ico_eq_sum_range _ _ _
        _ ≤ ∑ m ∈ range (T - k), 1 / (1 + c * m) := by
          refine sum_le_sum fun m _ ↦ ?_
          rw [one_div]
          exact inv_anti₀ (by positivity) (hphase2 m)
        _ ≤ ∑ m ∈ range T, 1 / (1 + c * m) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
            fun m _ _ ↦ by positivity
        _ ≤ 1 + 1 / c * log (1 + c * T) := sum_harmonic_le hcpos T
        _ = 1 + 2 / η * log (1 + η * T / 2) := by rw [hc]; field_simp
  rw [← sum_range_add_sum_Ico _ hkT]
  linarith

/-! ### The number of wrong answers -/

/-- **With one right answer and no baseline, the expected number of wrong answers of sampled policy
gradient grows at most logarithmically with the number of attempts, for every constant step η >
0.** Let $Y$ be a finite set of answers with a right answer $a$. The softmax policy of logits
$\theta : Y \to \mathbb{R}$ gives the answer $y$ the probability
$\pi_\theta(y) = e^{\theta(y)}/\sum_z e^{\theta(z)}$. Let $J = \pi_\theta(a)$ and let
$x = J/(1 - J)$ be the odds of the right answer, with $x = 0$ when $J = 1$. After the answer $y$,
one step of policy gradient without baseline, with step $\eta$ and reward $r(y) = 1$ if $y = a$ and
$0$ otherwise, gives the logits $\theta^y = \theta + \eta\, r(y)\,(e_y - \pi_\theta)$, where $e_y$
is the indicator of $y$. Let $W(\theta, T)$ be the expected number of wrong answers in $T$ attempts
from the logits $\theta$: $W(\theta, 0) = 0$ and
$W(\theta, T + 1) = \sum_y \pi_\theta(y)\,(\mathbf{1}\{y \ne a\} + W(\theta^y, T))$. Let $\theta_0$
be the initial logits, $\theta_{j+1} = \theta_j^a$ the logits after $j + 1$ right answers, and
$J_j = \pi_{\theta_j}(a)$. Let $T$ be a number of attempts.

1. For every real $\eta$: $W(\theta_0, T) \le \sum_{j < T} (1 - J_j)/J_j$.
2. If $\eta > 0$: $W(\theta_0, T) \le \frac{(1 - J_0)/J_0}{1 - e^{-\eta/2}} + 1 + L_T$, where
   $L_T = \frac{2}{\eta} \log\bigl(1 + \frac{\eta T}{2}\bigr)$.

With a wrong answer, $(1 - J_0)/J_0 = 1/x_0$ for the odds $x_0$ at the start, so for every step
$\eta > 0$ the bound is $1/x_0$ times a constant that depends on $\eta$, plus $1$, plus $L_T$.

Source: J. Mei, Z. Zhong, B. Dai, A. Agarwal, Cs. Szepesvári and D. Schuurmans, *Stochastic Gradient
Succeeds for Bandits*, ICML 2023 (PMLR 202) (not read; unverified) prove that this update, their
Algorithm 1, converges to an optimal policy on bandits at the rate $O(1/t)$ for a small enough
constant step size; their Theorem 5.5 (not read; unverified) gives an $O(\log T)$ regret, a bound of
the order of $\log T$ on the expected number of wrong answers, for a specific small constant step
size, with an implicit constant, under their Assumption 2.1 (not read; unverified) that no two
answers have the same reward, which fails here with three answers or more. Derived here: item 1, and
item 2 for every step $\eta > 0$ with explicit constants in the case of one right answer, with their
proofs. -/
theorem mistakes_le (η : ℝ) (a : Y) (θ₀ : Y → ℝ) (T : ℕ) :
    mistakes η a T θ₀ ≤ ∑ j ∈ range T, (1 - softmax ((step η a a)^[j] θ₀) a) /
      softmax ((step η a a)^[j] θ₀) a ∧
    (0 < η → mistakes η a T θ₀ ≤ (1 - softmax θ₀ a) / softmax θ₀ a / (1 - exp (-(η / 2))) + 1 +
      2 / η * log (1 + η * T / 2)) := by
  have hne : Nonempty Y := ⟨a⟩
  set u : (Y → ℝ) → ℝ := fun θ ↦ (1 - softmax θ a) / softmax θ a with hu
  have hu0 : ∀ θ, 0 ≤ u θ := fun θ ↦
    div_nonneg (by linarith [softmax_le_one a θ]) (softmax_pos θ a).le
  -- The waiting time: the expected number of wrong answers is at most the sum of the inverse odds.
  have part1 : ∀ T θ, mistakes η a T θ ≤ ∑ j ∈ range T, u ((step η a a)^[j] θ) := by
    intro T
    induction T with
    | zero => intro θ; simp [mistakes]
    | succ T ih =>
      intro θ
      rw [mistakes_succ]
      set J := softmax θ a
      have hJ : 0 < J := softmax_pos θ a
      have hJ1 : J ≤ 1 := softmax_le_one a θ
      set R := ∑ j ∈ range T, u ((step η a a)^[j + 1] θ)
      have h1 : ∑ j ∈ range T, u ((step η a a)^[j] θ) ≤ u θ + R := by
        have := sum_range_succ' (fun j ↦ u ((step η a a)^[j] θ)) T
        rw [sum_range_succ] at this
        simp only [Function.iterate_zero, id] at this
        linarith [hu0 ((step η a a)^[T] θ)]
      have h2 : mistakes η a T (step η a a θ) ≤ R := by
        refine (ih _).trans (le_of_eq (sum_congr rfl fun j _ ↦ ?_))
        rw [Function.iterate_succ_apply]
      have e : (1 - J) * (1 + u θ) = u θ := by
        change (1 - J) * (1 + (1 - J) / J) = (1 - J) / J
        field_simp; ring
      rw [sum_range_succ']
      simp only [Function.iterate_zero, id]
      have h3 := mul_le_mul_of_nonneg_left (add_le_add_left ((ih θ).trans h1) 1)
        (sub_nonneg.2 hJ1)
      have h4 := mul_le_mul_of_nonneg_left h2 hJ.le
      nlinarith
  refine ⟨part1 T θ₀, fun hη ↦ (part1 T θ₀).trans ?_⟩
  set θ : ℕ → Y → ℝ := fun j ↦ (step η a a)^[j] θ₀
  rcases (univ.erase a).eq_empty_or_nonempty with hE | hE
  · -- Without a wrong answer every term vanishes.
    have hz : ∀ θ', u θ' = 0 := fun θ' ↦ by
      simp only [hu, (odds_eq a θ').2, hE, sum_empty, zero_div]
    simp only [hz, sum_const_zero]
    have hT0 : (0 : ℝ) ≤ η * T / 2 := by positivity
    have := log_nonneg (show (1 : ℝ) ≤ 1 + η * T / 2 by linarith)
    have := hu0 θ₀
    have h1 : 0 < 1 - exp (-(η / 2)) := by
      have := Real.exp_lt_one_iff.2 (show -(η / 2) < 0 by linarith); linarith
    have : 0 ≤ (1 - softmax θ₀ a) / softmax θ₀ a / (1 - exp (-(η / 2))) := by positivity
    have : 0 ≤ 2 / η * log (1 + η * T / 2) := by positivity
    linarith
  · -- With a wrong answer the odds are positive and `u = 1 / odds`.
    have hodds_pos : ∀ θ', 0 < odds a θ' := fun θ' ↦ by
      rw [(odds_eq a θ').1]; exact div_pos (exp_pos _) (sum_pos (fun b _ ↦ exp_pos _) hE)
    have hinv : ∀ θ', u θ' = (odds a θ')⁻¹ := fun θ' ↦ by simp only [hu, odds, inv_div]
    have := sum_inv_le hη (fun j ↦ odds a (θ j)) (hodds_pos _)
      (fun j ↦ by
        have := odds_step_ge hη.le a (θ j)
        simpa [θ, Function.iterate_succ_apply'] using this) T
    simp only [θ, Function.iterate_zero, id] at this
    simp only [hinv]
    have h0 : (1 - softmax θ₀ a) / softmax θ₀ a = (odds a θ₀)⁻¹ := hinv θ₀
    rw [h0]
    exact this

/-- **With one right answer and no baseline, for every step size the expected number of wrong
answers of sampled policy gradient is at least (1 − 1/e)(1 − J₀)/J₀ once T ≥ 1/J₀, where J₀ is the
initial probability of the right answer.** Let $Y$ be a finite set of answers with a right answer
$a$. The softmax policy of logits $\theta : Y \to \mathbb{R}$ gives the answer $y$ the probability
$\pi_\theta(y) = e^{\theta(y)}/\sum_z e^{\theta(z)}$. After the answer $y$, one step of policy
gradient without baseline, with step $\eta$ and reward $r(y) = 1$ if $y = a$ and $0$ otherwise,
gives the logits $\theta^y = \theta + \eta\, r(y)\,(e_y - \pi_\theta)$, where $e_y$ is the
indicator of $y$. Let $W(\theta, T)$ be the expected number of wrong answers in $T$ attempts from
the logits $\theta$: $W(\theta, 0) = 0$ and
$W(\theta, T + 1) = \sum_y \pi_\theta(y)\,(\mathbf{1}\{y \ne a\} + W(\theta^y, T))$. Let $\theta_0$
be the initial logits and $J_0 = \pi_{\theta_0}(a)$. Let $\eta$ be real and $T$ a number of
attempts.

1. $\frac{1 - J_0}{J_0}\bigl(1 - (1 - J_0)^T\bigr) \le W(\theta_0, T)$.
2. If $J_0 T \ge 1$: $(1 - e^{-1})\,\frac{1 - J_0}{J_0} \le W(\theta_0, T)$.

Source: derived here. The convergence of this update, Algorithm 1 of J. Mei, Z. Zhong, B. Dai, A.
Agarwal, Cs. Szepesvári and D. Schuurmans, *Stochastic Gradient Succeeds for Bandits*, ICML 2023
(PMLR 202) (not read; unverified), to an optimal policy on bandits, at the rate $O(1/t)$ for a small
enough constant step size, is proved there; their Theorem 5.5 (not read; unverified) gives an
$O(\log T)$ regret, a bound of the order of $\log T$ on the expected number of wrong answers, for a
specific small constant step size, with an implicit constant, under their Assumption 2.1 (not read;
unverified) that no two answers have the same reward, which fails here with three answers or
more. -/
theorem mistakes_ge (η : ℝ) (a : Y) (θ₀ : Y → ℝ) (T : ℕ) :
    (1 - softmax θ₀ a) / softmax θ₀ a * (1 - (1 - softmax θ₀ a) ^ T) ≤ mistakes η a T θ₀ ∧
    (1 ≤ softmax θ₀ a * T →
      (1 - exp (-1)) * ((1 - softmax θ₀ a) / softmax θ₀ a) ≤ mistakes η a T θ₀) := by
  have hne : Nonempty Y := ⟨a⟩
  set J := softmax θ₀ a with hJdef
  have hJ : 0 < J := softmax_pos θ₀ a
  have hJ1 : J ≤ 1 := softmax_le_one a θ₀
  -- The wrong answers before the first right one.
  have h1 : ∀ T, (1 - J) / J * (1 - (1 - J) ^ T) ≤ mistakes η a T θ₀ := by
    intro T
    induction T with
    | zero => simp [mistakes]
    | succ T ih =>
      rw [mistakes_succ]
      have h0 := mistakes_nonneg η a T (step η a a θ₀)
      have e : (1 - J) / J * (1 - (1 - J) ^ (T + 1)) =
          (1 - J) * (1 + (1 - J) / J * (1 - (1 - J) ^ T)) := by
        field_simp; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left (add_le_add_left ih 1) (sub_nonneg.2 hJ1)
      have := mul_nonneg hJ.le h0
      linarith
  refine ⟨h1 T, fun hT ↦ (le_trans ?_ (h1 T))⟩
  -- `(1 - J)^T ≤ e^{-J T} ≤ e^{-1}`.
  have hpow : (1 - J) ^ T ≤ exp (-1) := by
    calc (1 - J) ^ T ≤ exp (-J) ^ T := by
          refine pow_le_pow_left₀ (sub_nonneg.2 hJ1) ?_ T
          linarith [add_one_le_exp (-J)]
      _ = exp (-(J * T)) := by rw [← exp_nat_mul]; ring_nf
      _ ≤ exp (-1) := exp_le_exp.2 (by linarith)
  have hu : 0 ≤ (1 - J) / J := div_nonneg (sub_nonneg.2 hJ1) hJ.le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) hu

end Cslib.MachineLearning.VerifiableRewards.SampledGradientMistakes
