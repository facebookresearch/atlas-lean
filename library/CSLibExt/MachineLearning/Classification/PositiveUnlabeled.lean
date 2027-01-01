/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive and unlabeled data, with positives labelled completely at random

Clicks, likes and bug reports label some positive examples and leave everything else unlabeled. What
does a classifier trained on such data learn, and why can the risk estimate built to correct it fall
below zero? Suppose each positive example is labelled with the same probability $c$, whatever its
input, and no negative example is labelled. Then the probability that an input is labelled is $c$
times the probability that it is positive, so the probability of a label given an input, which a
classifier of labelled against unlabeled estimates, never exceeds $c$. For any laws $P$ of the
positives and $N$ of the negatives, a prior $\pi \in [0, 1]$ of the positive class and a loss
$\ell_-$ against the negative class integrable for both laws, the number
$\pi \int \ell_+\,dP + (1 - \pi) \int \ell_-\,dN$ can be written with the positives and the
unlabeled mixture only; it is the risk when the loss $\ell_+$ against the positive class is
integrable for $P$ too. For $\pi \ge 0$ and losses in $[0, 1]$, its empirical version is at least
$-\pi$, and with at least one labelled point the 0–1 loss of a classifier positive on the labelled
points and negative on the unlabeled ones reaches $-\pi$; the clipped estimate stays at least $0$.

* `classPosterior` and `labelPosterior`: for real weights $w(x, y, s)$ of an input $x$, a class $y$
  and a label $s$, the shares $\eta(x)$ of the positive class and $g(x)$ of the labelled points at
  $x$; for nonnegative weights with a positive total at $x$ they are the probabilities that $y$ is
  positive and that $s$ is set given $x$.
* `labelPosterior_eq`: if no negative is labelled and every positive is labelled with probability
  $c$, then $g(x) = c\,\eta(x)$ at every input, and $g(x) \le c$ for nonnegative weights and
  $c \ge 0$.
* `unbiased_risk`: for measures $P$ and $N$, $\pi \in [0, 1]$ and a loss $\ell_-$ integrable for $P$
  and $N$, $\pi \int \ell_+\,dP + \int \ell_-\,dU - \pi \int \ell_-\,dP$ equals
  $\pi \int \ell_+\,dP + (1 - \pi) \int \ell_-\,dN$ with $U = \pi P + (1 - \pi) N$.
* `puRisk` and `nnPuRisk`: the empirical risk built on this identity from $n_P$ labelled and $n_U$
  unlabeled points, and the clipped estimate, in which the part estimating the loss on the negatives
  is replaced by its maximum with $0$.
* `puRisk_bounds`: for $\pi \ge 0$ and losses in $[0, 1]$, the empirical risk is at least $-\pi$,
  the clipped estimate is at least $0$, and the two agree when the part that is clipped is at least
  $0$.
* `puRisk_reaches_neg`: for $\pi \ge 0$, $n_P \ge 1$ and the 0–1 loss of a classifier positive on
  the labelled points and negative on the unlabeled points, the empirical risk is $-\pi$ and the
  clipped estimate is $0$.

**Reading.** With $c = 0.3$ the probability of a label given an input never exceeds $0.3$, so a
classifier of labelled against unlabeled that computes it exactly and thresholds it at $1/2$ calls
every input negative, even an input positive for sure. With $\pi = 0.4$ and at least one labelled
point, the 0–1 loss of a classifier that is positive on every labelled point and negative on every
unlabeled point has empirical risk $-0.4$.

## References

* C. Elkan and K. Noto, *Learning classifiers from only positive and unlabeled data*, Proceedings of
  the 14th ACM SIGKDD International Conference on Knowledge Discovery and Data Mining (2008).
* M. C. du Plessis, G. Niu and M. Sugiyama, *Analysis of learning from positive and unlabeled data*,
  Advances in Neural Information Processing Systems 27 (2014).
* R. Kiryo, G. Niu, M. C. du Plessis and M. Sugiyama, *Positive-unlabeled learning with non-negative
  risk estimator*, Advances in Neural Information Processing Systems 30 (2017). -/

@[expose] public section

namespace Cslib.MachineLearning.PositiveUnlabeled

open Finset MeasureTheory

/-! ### The finite model -/

section Finite

variable {X : Type*}

/-- **The share of the positive class at an input, for real weights of inputs, classes and
labels.** For real weights $w(x, y, s)$ of an input $x$, a class $y$ (true for positive) and a label
$s$ (true for labelled),
$$
\eta(x) = \frac{w(x, \mathrm{pos}, \mathrm{lab}) + w(x, \mathrm{pos}, \mathrm{unl})}
{\sum_{y, s} w(x, y, s)}.
$$
For nonnegative weights with a positive total at $x$, it is the probability that the class is
positive given $x$; when the total at $x$ is $0$ the value is $0$, by the convention $x / 0 = 0$.

Source: notation introduced here. -/
noncomputable def classPosterior (w : X → Bool → Bool → ℝ) (x : X) : ℝ :=
  (w x true true + w x true false) /
    (w x true true + w x true false + w x false true + w x false false)

/-- **The share of the labelled points at an input, for real weights of inputs, classes and
labels.** For real weights $w(x, y, s)$ of an input $x$, a class $y$ and a label $s$,
$$
g(x) = \frac{w(x, \mathrm{pos}, \mathrm{lab}) + w(x, \mathrm{neg}, \mathrm{lab})}
{\sum_{y, s} w(x, y, s)}.
$$
For nonnegative weights with a positive total at $x$, it is the probability of a label given $x$;
when the total at $x$ is $0$ the value is $0$, by the convention $x / 0 = 0$.

Source: notation introduced here. -/
noncomputable def labelPosterior (w : X → Bool → Bool → ℝ) (x : X) : ℝ :=
  (w x true true + w x false true) /
    (w x true true + w x true false + w x false true + w x false false)

/-- **If no negative is labelled and every positive is labelled with the same probability $c$, the
share of the labelled points at an input is $c$ times the share of the positive class, and at most
$c$ for nonnegative weights and $c \ge 0$.** Let $w(x, y, s)$ be real weights of an input $x$, a
class $y$ and a label $s$ such that $w(x, \mathrm{neg}, \mathrm{lab}) = 0$ and
$w(x, \mathrm{pos}, \mathrm{lab})$ is $c$ times
$w(x, \mathrm{pos}, \mathrm{lab}) + w(x, \mathrm{pos}, \mathrm{unl})$ at every input $x$. Then for
every input $x$:

1. $g(x) = c\,\eta(x)$;
2. if the weights at $x$ are nonnegative and $c \ge 0$, then $g(x) \le c$.

Source: in substance in C. Elkan and K. Noto, *Learning classifiers from only positive and unlabeled
data*, Proceedings of the 14th ACM SIGKDD International Conference on Knowledge Discovery and Data
Mining (2008). -/
theorem labelPosterior_eq (w : X → Bool → Bool → ℝ) {c : ℝ} (hneg : ∀ x, w x false true = 0)
    (hscar : ∀ x, w x true true = c * (w x true true + w x true false)) (x : X) :
    labelPosterior w x = c * classPosterior w x ∧
      ((∀ y s, 0 ≤ w x y s) → 0 ≤ c → labelPosterior w x ≤ c) := by
  have hl : labelPosterior w x = c * classPosterior w x := by
    rw [labelPosterior, classPosterior, hneg, add_zero, hscar x, mul_div_assoc]
    congr 2
    rw [← hscar x]
  refine ⟨hl, fun hw hc => ?_⟩
  rw [hl]
  have h1 : classPosterior w x ≤ 1 := by
    rw [classPosterior]
    rcases (show 0 ≤ w x true true + w x true false + w x false true + w x false false by
      have := hw true true; have := hw true false; have := hw false true; have := hw false false
      linarith).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]
      norm_num
    · rw [div_le_one hpos]
      have := hw false true; have := hw false false
      linarith
  nlinarith

end Finite

/-! ### The unbiased risk -/

/-- **For any measures $P$ of the positives and $N$ of the negatives, a prior $\pi \in [0, 1]$ of
the positive class and a loss $\ell_-$ integrable for $P$ and $N$, the number
$\pi \int \ell_+\,dP + (1 - \pi) \int \ell_-\,dN$ can be written with $P$ and the unlabeled mixture
$U = \pi P + (1 - \pi) N$ only.** Let $P$ and $N$
be measures on a measurable space, $0 \le \pi \le 1$, and $\ell_+$ and $\ell_-$ real functions with
$\ell_-$ integrable for $P$ and for $N$. Then
$$
\pi \int \ell_+\,dP + \int \ell_-\,dU - \pi \int \ell_-\,dP =
\pi \int \ell_+\,dP + (1 - \pi) \int \ell_-\,dN.
$$
For a classifier, $\ell_+(x)$ and $\ell_-(x)$ are its losses at $x$ against the positive and the
negative class. When $P$ and $N$ are probability laws and $\ell_+$ is integrable for $P$, the right
side is the risk of the classifier under the prior $\pi$. The identity itself needs no integrability
of $\ell_+$: with Lean's convention the integral of a function that is not integrable is $0$, and
then the right side is not a risk.

Source: in substance in M. C. du Plessis, G. Niu and M. Sugiyama, *Analysis of learning from
positive and unlabeled data*, Advances in Neural Information Processing Systems 27 (2014). -/
theorem unbiased_risk {Ω : Type*} [MeasurableSpace Ω] (P N : Measure Ω) {π : ℝ} (hπ0 : 0 ≤ π)
    (hπ1 : π ≤ 1) (lossPos lossNeg : Ω → ℝ) (hP : Integrable lossNeg P)
    (hN : Integrable lossNeg N) :
    π * ∫ x, lossPos x ∂P +
        ∫ x, lossNeg x ∂(ENNReal.ofReal π • P + ENNReal.ofReal (1 - π) • N) -
        π * ∫ x, lossNeg x ∂P =
      π * ∫ x, lossPos x ∂P + (1 - π) * ∫ x, lossNeg x ∂N := by
  rw [integral_add_measure (hP.smul_measure ENNReal.ofReal_ne_top)
      (hN.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hπ0, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]
  ring

/-! ### The empirical risks -/

section Empirical

variable {Ω : Type*} {nP nU : ℕ}

/-- **The empirical risk from labelled and unlabeled points, for a real weight $\pi$.** For a real
weight $\pi$ (the prior of the positive class when $\pi \in [0, 1]$), losses $\ell_+$ and $\ell_-$,
$n_P$ labelled points $x_1, \dots, x_{n_P}$ and $n_U$ unlabeled points $u_1, \dots, u_{n_U}$,
$$
\hat R = \frac{\pi}{n_P} \sum_i \ell_+(x_i) + \frac{1}{n_U} \sum_j \ell_-(u_j) -
\frac{\pi}{n_P} \sum_i \ell_-(x_i).
$$
For $n_P = 0$ or $n_U = 0$ the corresponding averages are $0$, by the convention $0^{-1} = 0$.

Source: the estimate of M. C. du Plessis, G. Niu and M. Sugiyama, *Analysis of learning from
positive and unlabeled data*, Advances in Neural Information Processing Systems 27 (2014). -/
noncomputable def puRisk (π : ℝ) (lossPos lossNeg : Ω → ℝ) (xP : Fin nP → Ω) (xU : Fin nU → Ω) :
    ℝ :=
  π * ((nP : ℝ)⁻¹ * ∑ k, lossPos (xP k)) + (nU : ℝ)⁻¹ * ∑ l, lossNeg (xU l) -
    π * ((nP : ℝ)⁻¹ * ∑ k, lossNeg (xP k))

/-- **The clipped empirical risk from labelled and unlabeled points, for a real weight $\pi$.**
With the notation and the conventions of the empirical risk,
$$
\tilde R = \frac{\pi}{n_P} \sum_i \ell_+(x_i) +
\max\Bigl(0, \frac{1}{n_U} \sum_j \ell_-(u_j) - \frac{\pi}{n_P} \sum_i \ell_-(x_i)\Bigr).
$$
Only the second term is clipped at $0$. For $\pi \ge 0$ and losses against the positive class that
are nonnegative the value is at least $0$; for other $\pi$ or losses it can be negative.

Source: the estimate of R. Kiryo, G. Niu, M. C. du Plessis and M. Sugiyama, *Positive-unlabeled
learning with non-negative risk estimator*, Advances in Neural Information Processing Systems 30
(2017). -/
noncomputable def nnPuRisk (π : ℝ) (lossPos lossNeg : Ω → ℝ) (xP : Fin nP → Ω)
    (xU : Fin nU → Ω) : ℝ :=
  π * ((nP : ℝ)⁻¹ * ∑ k, lossPos (xP k)) +
    max 0 ((nU : ℝ)⁻¹ * ∑ l, lossNeg (xU l) - π * ((nP : ℝ)⁻¹ * ∑ k, lossNeg (xP k)))

-- An average of numbers in `[0, 1]` lies in `[0, 1]`.
private lemma avg_mem {n : ℕ} (f : Fin n → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    0 ≤ (n : ℝ)⁻¹ * ∑ i, f i ∧ (n : ℝ)⁻¹ * ∑ i, f i ≤ 1 := by
  refine ⟨mul_nonneg (by positivity) (sum_nonneg fun i _ => h0 i), ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hle : ∑ i, f i ≤ n := by
      calc ∑ i, f i ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => h1 i
        _ = n := by simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [inv_mul_le_iff₀ hn', mul_one]
    exact hle

/-- **For a prior $\pi \ge 0$ and losses in $[0, 1]$, the empirical risk from labelled and
unlabeled points is at least $-\pi$, the clipped estimate is at least $0$, and the two agree when
the part that is clipped is at least $0$.** Let $\pi \ge 0$, let $\ell_+$ and $\ell_-$ take values
in $[0, 1]$, and let $x_1, \dots, x_{n_P}$ and $u_1, \dots, u_{n_U}$ be points. Then:

1. $\hat R \ge -\pi$;
2. $\tilde R \ge 0$;
3. if $\frac{1}{n_U} \sum_j \ell_-(u_j) - \frac{\pi}{n_P} \sum_i \ell_-(x_i) \ge 0$, then
   $\tilde R = \hat R$.

Source: in substance, the negative values and their correction are discussed in R. Kiryo, G. Niu, M.
C. du Plessis and M. Sugiyama, *Positive-unlabeled learning with non-negative risk estimator*,
Advances in Neural Information Processing Systems 30 (2017); the bounds are derived here. -/
theorem puRisk_bounds {π : ℝ} (hπ : 0 ≤ π) (lossPos lossNeg : Ω → ℝ)
    (hpos : ∀ x, 0 ≤ lossPos x ∧ lossPos x ≤ 1) (hneg : ∀ x, 0 ≤ lossNeg x ∧ lossNeg x ≤ 1)
    (xP : Fin nP → Ω) (xU : Fin nU → Ω) :
    -π ≤ puRisk π lossPos lossNeg xP xU ∧ 0 ≤ nnPuRisk π lossPos lossNeg xP xU ∧
      (0 ≤ (nU : ℝ)⁻¹ * ∑ l, lossNeg (xU l) - π * ((nP : ℝ)⁻¹ * ∑ k, lossNeg (xP k)) →
        nnPuRisk π lossPos lossNeg xP xU = puRisk π lossPos lossNeg xP xU) := by
  obtain ⟨a0, -⟩ := avg_mem (fun i => lossPos (xP i)) (fun i => (hpos _).1) (fun i => (hpos _).2)
  obtain ⟨b0, -⟩ := avg_mem (fun j => lossNeg (xU j)) (fun j => (hneg _).1) (fun j => (hneg _).2)
  obtain ⟨-, c1⟩ := avg_mem (fun i => lossNeg (xP i)) (fun i => (hneg _).1) (fun i => (hneg _).2)
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [puRisk]
    nlinarith
  · rw [nnPuRisk]
    have := le_max_left (0 : ℝ)
      ((nU : ℝ)⁻¹ * ∑ l, lossNeg (xU l) - π * ((nP : ℝ)⁻¹ * ∑ k, lossNeg (xP k)))
    nlinarith
  · rw [nnPuRisk, puRisk, max_eq_right h]
    ring

/-- **For a prior $\pi \ge 0$, $n_P \ge 1$ labelled points and the 0–1 loss of a classifier positive
on the labelled points and negative on the unlabeled points, the empirical risk is $-\pi$ and the
clipped estimate is $0$.** Let $\pi \ge 0$, $n_P \ge 1$, let $x_1, \dots, x_{n_P}$ and
$u_1, \dots, u_{n_U}$ be points and $f$ a classifier with $f(x_i)$ positive for every $i$ and
$f(u_j)$ negative for every $j$, and let $\ell_+(x) = 1$ when $f(x)$ is negative and $0$ otherwise,
$\ell_-(x) = 1$ when $f(x)$ is positive and $0$ otherwise. Then $\hat R = -\pi$ and $\tilde R = 0$.

Source: derived here. -/
theorem puRisk_reaches_neg {π : ℝ} (hπ : 0 ≤ π) (hnP : 0 < nP) (xP : Fin nP → Ω)
    (xU : Fin nU → Ω) (f : Ω → Bool) (hfP : ∀ k, f (xP k) = true) (hfU : ∀ l, f (xU l) = false) :
    puRisk π (fun x => if f x then 0 else 1) (fun x => if f x then 1 else 0) xP xU = -π ∧
      nnPuRisk π (fun x => if f x then 0 else 1) (fun x => if f x then 1 else 0) xP xU = 0 := by
  have hn : (nP : ℝ) ≠ 0 := by exact_mod_cast hnP.ne'
  simp only [puRisk, nnPuRisk, hfP, hfU, Bool.false_eq_true, ite_true, ite_false, sum_const_zero,
    mul_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn,
    zero_add]
  exact ⟨by ring, max_eq_left (by linarith)⟩

end Empirical

end Cslib.MachineLearning.PositiveUnlabeled
