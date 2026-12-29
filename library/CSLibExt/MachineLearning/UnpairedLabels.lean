/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SpecialFunctions.SigmoidLogOdds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue

/-!
# What a sigmoid loss on single labels trains

Instead of comparing two answers, people may only say of one answer whether it is good or bad. For
positive policy and reference probabilities, the good-label loss weights one minus the sigmoid of a
shifted log-ratio, and the bad-label loss weights the sigmoid itself. This module determines the
policy that minimizes such a loss.

Let $Y$ be a finite set of answers and $\pi_0 \ge 0$ weights on $Y$, for instance a reference law
from which the answers are drawn. Good labels have weight $a$ and bad ones weight $b$, and $\kappa >
0$ fixes the reference point $\log \kappa$, a fixed number that does not depend on the policy. For a
policy $p$ on $Y$, a probability vector, let $s_p(y) = p(y) / (p(y) + \kappa \pi_0(y))$, read as $0$
when $p(y) = \pi_0(y) = 0$; when $p(y)$ and $\pi_0(y)$ are positive this is the logistic function of
$\log(p(y)/\pi_0(y)) - \log \kappa$. For good-label probabilities $q(y) \in [0,1]$, the weighted
loss is $L(p) = \sum_y \pi_0(y) [a q(y) (1 - s_p(y)) + b (1 - q(y)) s_p(y)]$, an expectation when
the weights sum to one, and the value is $v(y) = a q(y) - b (1 - q(y))$. The statements take any
real numbers $q(y)$, $a$, $b$ and name the conditions that they use. All policies are allowed: there
are no parameters.

* `labelSigmoid_eq_sigmoid`: for $p(y) > 0$, $\pi_0(y) > 0$ and $\kappa > 0$,
  $s_p(y) = \sigma(\log(p(y)/\pi_0(y)) - \log \kappa)$, with $\sigma$ the logistic function.
* `unpairedLoss_eq`: $L(p) = \sum_y \pi_0(y) a q(y) - \sum_y \pi_0(y) v(y) s_p(y)$, so up to a term
  that does not depend on the policy only the value $v$ matters.
* `unpairedOptimum_isMinOn`: let $\pi_0 \ge 0$, $\kappa > 0$, $c > 0$ and
  $p^*(y) = \pi_0(y) (c \sqrt{v(y)_+} - \kappa)_+$ with $\sum_y p^*(y) = 1$. Then $p^*$ is the
  unique policy that minimizes $L$, and
  $L(p) - L(p^*) \ge (\kappa / c^2) \sum_y (p(y) - p^*(y))^2 / (p(y) + \kappa \pi_0(y))$ for every
  policy $p$.
* `existsUnique_level`: for $\pi_0 \ge 0$, $\kappa > 0$ and some answer with $\pi_0(y) > 0$ and
  $v(y) > 0$, there is exactly one $c > 0$ with $\sum_y \pi_0(y) (c \sqrt{v(y)_+} - \kappa)_+ = 1$.
* `conditional_unique_minimizer`: let $\pi_0 \ge 0$, $\kappa > 0$, $B$ a set of answers with
  $\pi_0(B) > 0$, $v = v_1 > 0$ on $B$ and $v \le v_2$ off $B$ (both asked only where $\pi_0(y) >
  0$), and $(\kappa + 1/\pi_0(B)) \sqrt{(v_2)_+} \le \kappa \sqrt{v_1}$. Then the unique minimizer
  is the reference given $B$: among the answers of positive reference weight, only those of largest
  value are kept.
* `exact_labels`: for $\pi_0 \ge 0$, $a > 0$, $b \ge 0$, $\kappa > 0$, labels that are never wrong
  ($q(y) \in \{0, 1\}$ where $\pi_0(y) > 0$) and $\pi_0(G) > 0$ for the set $G$ of good answers,
  the unique minimizer is the reference given $G$, for every $\kappa$, $a$ and $b$.

When the stated positive level exists, the minimizing policy assigns zero probability to answers
with $v(y) \le 0$ (equivalently $q(y) \le 1/2$ if $a = b > 0$) or with $c \sqrt{v(y)_+} \le \kappa$.
On its support, $p^*(y)/\pi_0(y) + \kappa = c \sqrt{v(y)}$.

## Implementation notes

Policies are real vectors with nonnegative entries of sum one. For each answer, the linear bound
$(\kappa / c^2)(p(y) - p^*(y))$ minus the change in $\pi_0 v s$ from $p^*$ to $p$ is at least the
corresponding square term of the gap. The linear bounds sum to $0$. The level exists by the
intermediate value theorem and is unique because the sum increases strictly where it is positive.

## References

* K. Ethayarajh, W. Xu, N. Muennighoff, D. Jurafsky and D. Kiela, *KTO: Model Alignment as Prospect
  Theoretic Optimization*, ICML 2024 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.UnpairedLabels

open Finset Real

variable {Y : Type*} [Fintype Y]

/-- **Ratio of a policy to its sum with the scaled reference.** Let $Y$ be a finite set, $\pi_0$ and
$p$ real functions on $Y$ and $\kappa$ a real number. For $y \in Y$ it is $s_p(y) = p(y) / (p(y) +
\kappa \pi_0(y))$, read as $0$ when the denominator is $0$; when $p(y)$, $\pi_0(y)$ and $\kappa$ are
positive it is the logistic function of $\log(p(y)/\pi_0(y)) - \log \kappa$.

Source: introduced here as notation. -/
noncomputable def labelSigmoid (π₀ : Y → ℝ) (κ : ℝ) (p : Y → ℝ) (y : Y) : ℝ :=
  p y / (p y + κ * π₀ y)

/-- **Value of an answer under good-or-bad labels.** Let $Y$ be a finite set of answers, $q$ a real
function on $Y$ (the probability that an answer is labeled good, in the intended reading) and $a$,
$b$ real numbers (the weights of the good and of the bad labels). The value of $y$ is $v(y) = a
q(y) - b (1 - q(y))$.

Source: introduced here. -/
def labelValue (q : Y → ℝ) (a b : ℝ) (y : Y) : ℝ := a * q y - b * (1 - q y)

/-- **Weighted loss on single good-or-bad labels.** Let $Y$ be a finite set of answers, $\pi_0$, $q$
and $p$ real functions on $Y$ and $a$, $b$, $\kappa$ real numbers, and let $s_p(y) = p(y) / (p(y) +
\kappa \pi_0(y))$, read as $0$ when the denominator is $0$. The loss is $L(p) = \sum_y \pi_0(y) [a
q(y) (1 - s_p(y)) + b (1 - q(y)) s_p(y)]$. In the intended reading, an answer is drawn from $\pi_0$
and labeled good with probability $q(y)$, and good and bad labels have the weights $a$ and $b$.

Source: The good- and bad-label terms are adapted from K. Ethayarajh, W. Xu, N. Muennighoff, D.
Jurafsky and D. Kiela, *KTO: Model Alignment as Prospect Theoretic Optimization*, ICML 2024 (not
read; unverified). Here the scale is one, the reference point is fixed at $\log\kappa$ for
$\kappa>0$, and the ratio formula extends the loss to arbitrary real inputs. -/
noncomputable def unpairedLoss (π₀ q : Y → ℝ) (a b κ : ℝ) (p : Y → ℝ) : ℝ :=
  ∑ y, π₀ y * (a * q y * (1 - labelSigmoid π₀ κ p y) + b * (1 - q y) * labelSigmoid π₀ κ p y)

/-- **Candidate minimizer at a level $c$.** Let $Y$ be a finite set, $\pi_0$ and $v$ real functions
on $Y$ and $\kappa$, $c$ real numbers. It is $p^*(y) = \pi_0(y) (c \sqrt{v(y)} - \kappa)_+$, where
the square root of a negative number is $0$, so that $\sqrt{v(y)} = \sqrt{v(y)_+}$.

Source: introduced here. -/
noncomputable def unpairedOptimum (π₀ v : Y → ℝ) (κ c : ℝ) (y : Y) : ℝ :=
  π₀ y * max (c * √(v y) - κ) 0

/-- **Reference given a set of answers.** Let $Y$ be a finite set, $\pi_0$ a real function on $Y$
and $B \subseteq Y$. It is $\pi_B(y) = \pi_0(y) / \sum_{z \in B} \pi_0(z)$ for $y \in B$ and $0$
otherwise, read as $0$ on $B$ when the sum is $0$.

Source: introduced here as notation. -/
noncomputable def conditional [DecidableEq Y] (π₀ : Y → ℝ) (B : Finset Y) (y : Y) : ℝ :=
  if y ∈ B then π₀ y / ∑ z ∈ B, π₀ z else 0

omit [Fintype Y] in
/-- **For positive policy and reference probabilities and a positive scale, the scaled ratio is the
logistic function of the shifted log-ratio.** Let $\pi_0(y) > 0$, $p(y) > 0$ and $\kappa > 0$. Then
$p(y) / (p(y) + \kappa \pi_0(y)) = \sigma(\log(p(y)/\pi_0(y)) - \log \kappa)$, where $\sigma(t) =
1/(1 + e^{-t})$.

Source: derived here. -/
theorem labelSigmoid_eq_sigmoid {π₀ p : Y → ℝ} {κ : ℝ} {y : Y} (h0 : 0 < π₀ y) (h : 0 < p y)
    (hκ : 0 < κ) :
    labelSigmoid π₀ κ p y = sigmoid (log (p y / π₀ y) - log κ) := by
  rw [sigmoid_log_sub_log (div_pos h h0) hκ, labelSigmoid]
  field_simp

/-- **Up to a term that does not depend on the policy, the loss on single labels depends on the
labels only through the value $v = aq - b(1 - q)$ of each answer.** Let $Y$ be a finite set of
answers and $\pi_0 : Y \to \mathbb{R}$, $q : Y \to \mathbb{R}$, $a, b, \kappa \in \mathbb{R}$. In
the intended reading, $\pi_0$ is the law from which the answers are drawn, $q(y)$ the probability
that the answer $y$ is labeled good, and $a$ and $b$ the weights of the good and of the bad labels.
For $p : Y \to \mathbb{R}$ let $s_p(y) = p(y) / (p(y) + \kappa \pi_0(y))$ (with $t / 0 = 0$), let
$L(p) = \sum_y \pi_0(y) [a q(y) (1 - s_p(y)) + b (1 - q(y)) s_p(y)]$ and
$v(y) = a q(y) - b (1 - q(y))$. Call $p$ a policy when $p(y) \ge 0$ for every $y$ and
$\sum_y p(y) = 1$. Then for every $p$,
$$L(p) = \sum_y \pi_0(y)\, a\, q(y) - \sum_y \pi_0(y)\, v(y)\, s_p(y).$$

Source: derived here, with its proof. The loss is that of KTO, K. Ethayarajh, W. Xu, N. Muennighoff,
D. Jurafsky and D. Kiela, *KTO: Model Alignment as Prospect Theoretic Optimization*, ICML 2024, with
$\beta = 1$ and the reference point fixed at $\log \kappa$ (not read; unverified). -/
theorem unpairedLoss_eq (π₀ q : Y → ℝ) (a b κ : ℝ) (p : Y → ℝ) :
    unpairedLoss π₀ q a b κ p =
      ∑ y, π₀ y * (a * q y) - ∑ y, π₀ y * labelValue q a b y * labelSigmoid π₀ κ p y := by
  rw [unpairedLoss, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [labelValue]
  ring

/-! ### The optimum -/

-- The gap of one answer: with `P = π(y)`, `R = π₀(y)` and `S` the candidate optimum at the level
-- `c`, the linear part minus the change of the weighted sigmoid is at least
-- `κ (P - S)² / (c² (P + κ R))`.
private lemma gap_ge {R P v κ c : ℝ} (hR : 0 ≤ R) (hP : 0 ≤ P) (hκ : 0 < κ) (hc : 0 < c) :
    κ * (P - R * max (c * √v - κ) 0) ^ 2 / (c ^ 2 * (P + κ * R)) ≤
      κ / c ^ 2 * (P - R * max (c * √v - κ) 0) -
        R * v * (P / (P + κ * R) -
          R * max (c * √v - κ) 0 / (R * max (c * √v - κ) 0 + κ * R)) := by
  rcases hR.lt_or_eq with hR | hR
  · have hPk : 0 < P + κ * R := by positivity
    rcases lt_or_ge 0 (c * √v - κ) with hpos | hneg
    · rw [max_eq_left hpos.le]
      have ht0 : 0 < √v := by
        by_contra h
        rw [not_lt] at h
        nlinarith
      have hv : v = √v ^ 2 := (sq_sqrt (sqrt_pos.1 ht0).le).symm
      generalize √v = t at hpos ht0 hv ⊢
      subst hv
      have hS : 0 < R * (c * t - κ) + κ * R := by nlinarith
      apply le_of_eq
      field_simp
      ring
    · rw [max_eq_right hneg]
      simp only [mul_zero, zero_div, zero_add, sub_zero]
      have hcv : c ^ 2 * v ≤ κ ^ 2 := by
        rcases le_or_gt v 0 with hv | hv
        · nlinarith [sq_nonneg c]
        · have ht2 : √v ^ 2 = v := sq_sqrt hv.le
          have h0 : 0 ≤ c * √v := mul_nonneg hc.le (sqrt_nonneg v)
          nlinarith
      have key : κ / c ^ 2 * P - R * v * (P / (P + κ * R)) - κ * P ^ 2 / (c ^ 2 * (P + κ * R)) =
          R * P * (κ ^ 2 - c ^ 2 * v) / (c ^ 2 * (P + κ * R)) := by
        field_simp
        ring
      have hnn : 0 ≤ R * P * (κ ^ 2 - c ^ 2 * v) / (c ^ 2 * (P + κ * R)) :=
        div_nonneg (mul_nonneg (mul_nonneg hR.le hP) (by linarith)) (by positivity)
      linarith
  · subst hR
    simp only [zero_mul, mul_zero, add_zero, zero_div, sub_zero]
    rcases hP.lt_or_eq with hP | hP
    · apply le_of_eq
      field_simp
    · subst hP
      simp

/-- **For weights $\pi_0 \ge 0$, $\kappa > 0$ and a level $c > 0$ at which $p^* = \pi_0 (c
\sqrt{v_+} - \kappa)_+$ has total mass one, with $v = aq - b(1 - q)$ the value of an answer, $p^*$
is the unique minimizer of the loss on single labels, with a quadratic gap.** Let $Y$ be a finite
set of answers and $\pi_0 : Y \to \mathbb{R}$, $q : Y \to \mathbb{R}$, $a, b, \kappa \in
\mathbb{R}$. In the intended reading, $\pi_0$ is the law from which the answers are drawn, $q(y)$
the probability that the answer $y$ is labeled good, and $a$ and $b$ the weights of the good and of
the bad labels. For $p : Y \to \mathbb{R}$ let $s_p(y) = p(y) / (p(y) + \kappa \pi_0(y))$ (with $t /
0 = 0$), let $L(p) = \sum_y \pi_0(y) [a q(y) (1 - s_p(y)) + b (1 - q(y)) s_p(y)]$ and $v(y) = a
q(y) - b (1 - q(y))$. Call $p$ a policy when $p(y) \ge 0$ for every $y$ and $\sum_y p(y) = 1$.
Assume $\pi_0(y) \ge 0$ for every $y$, $\kappa > 0$, $c > 0$, and let $p^*(y) = \pi_0(y) (c
\sqrt{v(y)_+} - \kappa)_+$ with $\sum_y p^*(y) = 1$. Then:

1. $p^*(y) \ge 0$ for every $y$, so $p^*$ is a policy;
2. for every policy $p$, $L(p^*) \le L(p)$;
3. for every policy $p$,
   $$\frac{\kappa}{c^2} \sum_y \frac{(p(y) - p^*(y))^2}{p(y) + \kappa \pi_0(y)} \le L(p) - L(p^*);$$
4. every policy $p$ with $L(p) \le L(p^*)$ is $p^*$.

Source: derived here, with its proof. The loss is that of KTO, K. Ethayarajh, W. Xu, N. Muennighoff,
D. Jurafsky and D. Kiela, *KTO: Model Alignment as Prospect Theoretic Optimization*, ICML 2024, with
$\beta = 1$ and the reference point fixed at $\log \kappa$ (not read; unverified). -/
theorem unpairedOptimum_isMinOn {π₀ q : Y → ℝ} (hπ₀ : ∀ y, 0 ≤ π₀ y) {a b κ c : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hsum : ∑ y, unpairedOptimum π₀ (labelValue q a b) κ c y = 1) :
    (∀ y, 0 ≤ unpairedOptimum π₀ (labelValue q a b) κ c y) ∧
    ∀ p : Y → ℝ, (∀ y, 0 ≤ p y) → ∑ y, p y = 1 →
      unpairedLoss π₀ q a b κ (unpairedOptimum π₀ (labelValue q a b) κ c) ≤
        unpairedLoss π₀ q a b κ p ∧
      κ / c ^ 2 * ∑ y, (p y - unpairedOptimum π₀ (labelValue q a b) κ c y) ^ 2 /
          (p y + κ * π₀ y) ≤
        unpairedLoss π₀ q a b κ p -
          unpairedLoss π₀ q a b κ (unpairedOptimum π₀ (labelValue q a b) κ c) ∧
      (unpairedLoss π₀ q a b κ p ≤
          unpairedLoss π₀ q a b κ (unpairedOptimum π₀ (labelValue q a b) κ c) →
        p = unpairedOptimum π₀ (labelValue q a b) κ c) := by
  set v := labelValue q a b with hv
  set S := unpairedOptimum π₀ v κ c with hS
  have hS0 : ∀ y, 0 ≤ S y := fun y => mul_nonneg (hπ₀ y) (le_max_right _ _)
  -- The gap of the loss.
  have hgap : ∀ p : Y → ℝ, (∀ y, 0 ≤ p y) → ∑ y, p y = 1 →
      κ / c ^ 2 * ∑ y, (p y - S y) ^ 2 / (p y + κ * π₀ y) ≤
        unpairedLoss π₀ q a b κ p - unpairedLoss π₀ q a b κ S := by
    intro p hp0 hp1
    rw [unpairedLoss_eq, unpairedLoss_eq]
    have hlin : ∑ y, κ / c ^ 2 * (p y - S y) = 0 := by
      rw [← mul_sum, sum_sub_distrib, hp1, hsum, sub_self, mul_zero]
    have hterm : ∀ y ∈ univ, κ * (p y - S y) ^ 2 / (c ^ 2 * (p y + κ * π₀ y)) ≤
        κ / c ^ 2 * (p y - S y) -
          π₀ y * v y * (labelSigmoid π₀ κ p y - labelSigmoid π₀ κ S y) := fun y _ =>
      gap_ge (hπ₀ y) (hp0 y) hκ hc
    have h := sum_le_sum hterm
    rw [sum_sub_distrib, hlin, zero_sub] at h
    have hleft : κ / c ^ 2 * ∑ y, (p y - S y) ^ 2 / (p y + κ * π₀ y) =
        ∑ y, κ * (p y - S y) ^ 2 / (c ^ 2 * (p y + κ * π₀ y)) := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [div_mul_div_comm]
    have hright : -∑ y, π₀ y * v y * (labelSigmoid π₀ κ p y - labelSigmoid π₀ κ S y) =
        ∑ y, π₀ y * (a * q y) - ∑ y, π₀ y * v y * labelSigmoid π₀ κ p y -
          (∑ y, π₀ y * (a * q y) - ∑ y, π₀ y * v y * labelSigmoid π₀ κ S y) := by
      simp only [mul_sub, sum_sub_distrib]
      ring
    rw [hleft]
    linarith
  have hfac : 0 < κ / c ^ 2 := by positivity
  refine ⟨hS0, fun p hp0 hp1 => ?_⟩
  -- Each term of the gap is nonnegative.
  have hnn : ∀ y, 0 ≤ (p y - S y) ^ 2 / (p y + κ * π₀ y) := fun y =>
    div_nonneg (sq_nonneg _) (add_nonneg (hp0 y) (mul_nonneg hκ.le (hπ₀ y)))
  have h := hgap p hp0 hp1
  have h0 : 0 ≤ κ / c ^ 2 * ∑ y, (p y - S y) ^ 2 / (p y + κ * π₀ y) :=
    mul_nonneg hfac.le (sum_nonneg fun y _ => hnn y)
  refine ⟨by linarith, h, fun hle => ?_⟩
  · have hsum0 : ∑ y, (p y - S y) ^ 2 / (p y + κ * π₀ y) = 0 := by
      have h0' : 0 ≤ ∑ y, (p y - S y) ^ 2 / (p y + κ * π₀ y) := sum_nonneg fun y _ => hnn y
      have : κ / c ^ 2 * ∑ y, (p y - S y) ^ 2 / (p y + κ * π₀ y) ≤ 0 := by linarith
      nlinarith
    funext y
    have hy := (sum_eq_zero_iff_of_nonneg fun y _ => hnn y).1 hsum0 y (mem_univ y)
    rcases div_eq_zero_iff.1 hy with h1 | h1
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
      linarith
    · have hp := hp0 y
      have hq := hπ₀ y
      have hpy : p y = 0 := by nlinarith
      have hqy : π₀ y = 0 := by nlinarith
      rw [hpy, hS, unpairedOptimum, hqy, zero_mul]

/-- **For weights $\pi_0 \ge 0$ and $\kappa > 0$, when some answer of positive weight has a positive
value $v$, exactly one level $c > 0$ gives $\pi_0 (c \sqrt{v_+} - \kappa)_+$ the total mass one.**
Let $Y$ be a finite set, $\pi_0, v : Y \to \mathbb{R}$ with $\pi_0(y) \ge 0$ for every $y$,
$\kappa > 0$, and assume that some $y$ has $\pi_0(y) > 0$ and $v(y) > 0$. Then there is exactly one
$c > 0$ with $$\sum_y \pi_0(y) \left(c \sqrt{v(y)_+} - \kappa\right)_+ = 1.$$

Source: derived here. -/
theorem existsUnique_level {π₀ v : Y → ℝ} (hπ₀ : ∀ y, 0 ≤ π₀ y) {κ : ℝ} (hκ : 0 < κ)
    (hv : ∃ y, 0 < π₀ y ∧ 0 < v y) :
    ∃! c, 0 < c ∧ ∑ y, unpairedOptimum π₀ v κ c y = 1 := by
  obtain ⟨y₀, hy₀, hv₀⟩ := hv
  set g : ℝ → ℝ := fun c => ∑ y, unpairedOptimum π₀ v κ c y with hg
  have hterm_nn : ∀ c y, 0 ≤ unpairedOptimum π₀ v κ c y := fun c y =>
    mul_nonneg (hπ₀ y) (le_max_right _ _)
  have hcont : Continuous g := by
    refine continuous_finsetSum _ fun y _ => ?_
    exact continuous_const.mul
      (((continuous_id.mul continuous_const).sub continuous_const).max continuous_const)
  have hg0 : g 0 = 0 := by
    simp only [hg, unpairedOptimum, zero_mul, zero_sub]
    simp [hκ.le]
  have hsq : 0 < √(v y₀) := sqrt_pos.2 hv₀
  set C := (κ + 1 / π₀ y₀) / √(v y₀) with hC
  have hC0 : 0 < C := by positivity
  have hterm : unpairedOptimum π₀ v κ C y₀ = 1 := by
    simp only [unpairedOptimum, hC]
    rw [div_mul_cancel₀ _ hsq.ne', show κ + 1 / π₀ y₀ - κ = 1 / π₀ y₀ by ring,
      max_eq_left (by positivity)]
    field_simp
  have hgC : 1 ≤ g C := by
    rw [← hterm]
    exact single_le_sum (f := fun y => unpairedOptimum π₀ v κ C y) (fun y _ => hterm_nn C y)
      (mem_univ y₀)
  obtain ⟨c, hcmem, hgc⟩ := intermediate_value_Icc hC0.le hcont.continuousOn
    ⟨by rw [hg0]; exact zero_le_one, hgC⟩
  have hcpos : 0 < c := by
    rcases hcmem.1.lt_or_eq with h | h
    · exact h
    · rw [← h, hg0] at hgc
      exact absurd hgc zero_ne_one
  -- The sum increases strictly where it is positive.
  have mono : ∀ c₁ c₂, c₁ < c₂ → g c₁ = 1 → g c₁ < g c₂ := by
    intro c₁ c₂ h12 hg1
    have hex : ∃ y ∈ univ, 0 < unpairedOptimum π₀ v κ c₁ y := by
      by_contra hno
      push Not at hno
      have := sum_nonpos hno
      change g c₁ ≤ 0 at this
      linarith
    obtain ⟨y, -, hy⟩ := hex
    refine sum_lt_sum (fun z _ => ?_) ⟨y, mem_univ y, ?_⟩
    · exact mul_le_mul_of_nonneg_left (max_le_max (by nlinarith [sqrt_nonneg (v z)]) le_rfl)
        (hπ₀ z)
    · have hπy : 0 < π₀ y := by
        by_contra h
        rw [not_lt] at h
        have : π₀ y = 0 := le_antisymm h (hπ₀ y)
        simp [unpairedOptimum, this] at hy
      have hmax : 0 < max (c₁ * √(v y) - κ) 0 := pos_of_mul_pos_right hy (hπ₀ y)
      have h1 : 0 < c₁ * √(v y) - κ := by
        rcases lt_max_iff.1 hmax with h | h
        · exact h
        · exact absurd h (lt_irrefl 0)
      have hsv : 0 < √(v y) := by
        by_contra h
        rw [not_lt] at h
        have : √(v y) = 0 := le_antisymm h (sqrt_nonneg _)
        rw [this] at h1
        linarith
      have h2 : c₁ * √(v y) - κ < c₂ * √(v y) - κ := by nlinarith
      simp only [unpairedOptimum]
      rw [max_eq_left h1.le, max_eq_left (by linarith)]
      exact mul_lt_mul_of_pos_left h2 hπy
  refine ⟨c, ⟨hcpos, hgc⟩, fun c' ⟨_, hgc'⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := mono c' c h hgc'
    change g c' < g c at this
    change g c = 1 at hgc
    change g c' = 1 at hgc'
    linarith
  · have := mono c c' h hgc
    change g c < g c' at this
    change g c = 1 at hgc
    change g c' = 1 at hgc'
    linarith

/-! ### When only the best answers are kept -/

/-- **For weights $\pi_0 \ge 0$, $\kappa > 0$ and a set $B$ of positive weight, when, among the
answers of positive weight, those of $B$ have a common positive value and the others a low enough
value for $\kappa$, the unique minimizer of the loss on single labels is the reference given $B$.**
Let $Y$ be a finite set of answers and $\pi_0 : Y \to \mathbb{R}$, $q : Y \to \mathbb{R}$, $a, b,
\kappa \in \mathbb{R}$. In the intended reading, $\pi_0$ is the law from which the answers are
drawn, $q(y)$ the probability that the answer $y$ is labeled good, and $a$ and $b$ the weights of
the good and of the bad labels. For $p : Y \to \mathbb{R}$ let $s_p(y) = p(y) / (p(y) + \kappa
\pi_0(y))$ (with $t / 0 = 0$), let $L(p) = \sum_y \pi_0(y) [a q(y) (1 - s_p(y)) + b (1 - q(y))
s_p(y)]$ and $v(y) = a q(y) - b (1 - q(y))$. Call $p$ a policy when $p(y) \ge 0$ for every $y$ and
$\sum_y p(y) = 1$. For a set $B$ of answers with $\pi_0(B) = \sum_{y \in B} \pi_0(y) > 0$, let
$\pi_B$ be the reference given $B$: $\pi_B(y) = \pi_0(y)/\pi_0(B)$ for $y \in B$ and $0$ otherwise.
Assume $\pi_0(y) \ge 0$ for every $y$, $\kappa > 0$, $\pi_0(B) > 0$, $v_1 > 0$, $v(y) = v_1$ for
every $y \in B$ with $\pi_0(y) \neq 0$, $v(y) \le v_2$ for every $y \notin B$ with $\pi_0(y) \neq
0$, and $(\kappa + 1/\pi_0(B)) \sqrt{(v_2)_+} \le \kappa \sqrt{v_1}$. Then:

1. $\pi_B$ is a policy;
2. for every policy $p$, $L(\pi_B) \le L(p)$;
3. every policy $p$ with $L(p) \le L(\pi_B)$ is $\pi_B$.

Source: derived here, with its proof. The loss is that of KTO, K. Ethayarajh, W. Xu, N. Muennighoff,
D. Jurafsky and D. Kiela, *KTO: Model Alignment as Prospect Theoretic Optimization*, ICML 2024, with
$\beta = 1$ and the reference point fixed at $\log \kappa$ (not read; unverified). -/
theorem conditional_unique_minimizer [DecidableEq Y] {π₀ q : Y → ℝ} (hπ₀ : ∀ y, 0 ≤ π₀ y)
    {a b κ : ℝ} (hκ : 0 < κ) {B : Finset Y} (hB : 0 < ∑ y ∈ B, π₀ y) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁)
    (hin : ∀ y ∈ B, π₀ y ≠ 0 → labelValue q a b y = v₁)
    (hout : ∀ y ∉ B, π₀ y ≠ 0 → labelValue q a b y ≤ v₂)
    (hgap : (κ + 1 / ∑ y ∈ B, π₀ y) * √v₂ ≤ κ * √v₁) :
    (∀ y, 0 ≤ conditional π₀ B y) ∧ ∑ y, conditional π₀ B y = 1 ∧
    ∀ p : Y → ℝ, (∀ y, 0 ≤ p y) → ∑ y, p y = 1 →
      unpairedLoss π₀ q a b κ (conditional π₀ B) ≤ unpairedLoss π₀ q a b κ p ∧
      (unpairedLoss π₀ q a b κ p ≤ unpairedLoss π₀ q a b κ (conditional π₀ B) →
        p = conditional π₀ B) := by
  set m := ∑ y ∈ B, π₀ y with hm
  have hs1 : 0 < √v₁ := sqrt_pos.2 hv₁
  set c := (κ + 1 / m) / √v₁ with hc
  have hc0 : 0 < c := by positivity
  have heq : unpairedOptimum π₀ (labelValue q a b) κ c = conditional π₀ B := by
    funext y
    unfold unpairedOptimum conditional
    by_cases h0 : π₀ y = 0
    · simp [h0]
    split_ifs with hy
    · rw [hin y hy h0, hc, div_mul_cancel₀ _ hs1.ne', show κ + 1 / m - κ = 1 / m by ring,
        max_eq_left (by positivity), mul_one_div]
    · have hle : c * √(labelValue q a b y) ≤ κ := by
        calc c * √(labelValue q a b y) ≤ c * √v₂ :=
              mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hout y hy h0)) hc0.le
          _ ≤ κ := by
              rw [hc, div_mul_eq_mul_div, div_le_iff₀ hs1]
              exact hgap
      rw [max_eq_right (by linarith), mul_zero]
  have hsum : ∑ y, unpairedOptimum π₀ (labelValue q a b) κ c y = 1 := by
    rw [heq]
    unfold conditional
    rw [sum_ite_mem, univ_inter, ← sum_div, div_self hB.ne']
  obtain ⟨h1, h2⟩ := unpairedOptimum_isMinOn hπ₀ hκ hc0 hsum
  rw [heq] at h1 h2 hsum
  exact ⟨h1, hsum, fun p hp0 hp1 => ⟨(h2 p hp0 hp1).1, (h2 p hp0 hp1).2.2⟩⟩

/-- **For weights $\pi_0 \ge 0$, $a > 0$, $b \ge 0$, $\kappa > 0$ and labels that are never wrong on
the answers of positive weight, with good answers of positive total weight, the unique minimizer of
the loss on single labels is the reference given the good answers.** Let $Y$ be a finite set of
answers and $\pi_0 : Y \to \mathbb{R}$, $q : Y \to \mathbb{R}$, $a, b, \kappa \in \mathbb{R}$. In
the intended reading, $\pi_0$ is the law from which the answers are drawn, $q(y)$ the probability
that the answer $y$ is labeled good, and $a$ and $b$ the weights of the good and of the bad labels.
For $p : Y \to \mathbb{R}$ let $s_p(y) = p(y) / (p(y) + \kappa \pi_0(y))$ (with $t / 0 = 0$), let
$L(p) = \sum_y \pi_0(y) [a q(y) (1 - s_p(y)) + b (1 - q(y)) s_p(y)]$ and $v(y) = a q(y) - b (1 -
q(y))$. Call $p$ a policy when $p(y) \ge 0$ for every $y$ and $\sum_y p(y) = 1$. For a set $B$ of
answers with $\pi_0(B) = \sum_{y \in B} \pi_0(y) > 0$, let $\pi_B$ be the reference given $B$:
$\pi_B(y) = \pi_0(y)/\pi_0(B)$ for $y \in B$ and $0$ otherwise. Assume $\pi_0(y) \ge 0$ for every
$y$, $a > 0$, $b \ge 0$, $\kappa > 0$, $q(y) \in \{0, 1\}$ for every $y$ with $\pi_0(y) \neq 0$, and
$\pi_0(G) > 0$ for the set $G = \{y : q(y) = 1\}$. Then:

1. $\pi_G$ is a policy;
2. for every policy $p$, $L(\pi_G) \le L(p)$;
3. every policy $p$ with $L(p) \le L(\pi_G)$ is $\pi_G$.

Source: derived here, with its proof. The loss is that of KTO, K. Ethayarajh, W. Xu, N. Muennighoff,
D. Jurafsky and D. Kiela, *KTO: Model Alignment as Prospect Theoretic Optimization*, ICML 2024, with
$\beta = 1$ and the reference point fixed at $\log \kappa$ (not read; unverified). -/
theorem exact_labels [DecidableEq Y] {π₀ q : Y → ℝ} (hπ₀ : ∀ y, 0 ≤ π₀ y) {a b κ : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hκ : 0 < κ) (hq : ∀ y, π₀ y ≠ 0 → q y = 0 ∨ q y = 1)
    (hG : 0 < ∑ y ∈ univ.filter (fun y => q y = 1), π₀ y) :
    (∀ y, 0 ≤ conditional π₀ (univ.filter fun y => q y = 1) y) ∧
    ∑ y, conditional π₀ (univ.filter fun y => q y = 1) y = 1 ∧
    ∀ p : Y → ℝ, (∀ y, 0 ≤ p y) → ∑ y, p y = 1 →
      unpairedLoss π₀ q a b κ (conditional π₀ (univ.filter fun y => q y = 1)) ≤
        unpairedLoss π₀ q a b κ p ∧
      (unpairedLoss π₀ q a b κ p ≤
          unpairedLoss π₀ q a b κ (conditional π₀ (univ.filter fun y => q y = 1)) →
        p = conditional π₀ (univ.filter fun y => q y = 1)) := by
  refine conditional_unique_minimizer hπ₀ hκ hG ha (v₂ := 0) (fun y hy _ => ?_)
    (fun y hy h => ?_) ?_
  · rw [mem_filter] at hy
    simp [labelValue, hy.2]
  · rw [mem_filter] at hy
    have h0 : q y = 0 := (hq y h).resolve_right fun h1 => hy ⟨mem_univ y, h1⟩
    simp [labelValue, h0, hb]
  · rw [sqrt_zero, mul_zero]
    exact mul_nonneg hκ.le (sqrt_nonneg a)

end Cslib.MachineLearning.UnpairedLabels
