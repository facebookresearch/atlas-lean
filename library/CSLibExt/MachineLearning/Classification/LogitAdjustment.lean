/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Discriminative.LogisticRegression
import CSLibExt.MachineLearning.LatentVariable.BernoulliMixture

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logit adjustment for finite inputs and classes: the classifiers of least balanced error

On long-tailed data the classifier that predicts the most likely class can ignore a rare class. The
balanced error, the mean over the classes of the error rate within each class, counts every class
equally. Which classifiers minimize it, and which training loss learns them? Take a finite set $X$
of inputs, a nonempty finite set $C$ of classes, a joint law $p(x, y)$ and the class priors
$\pi_y = \sum_x p(x, y) > 0$. The classifiers of least balanced error are exactly those that
predict, at every input, a class that maximizes $p(x, y) / \pi_y$. For a positive joint law, the
cross-entropy with the logits shifted by $\tau \log \pi_y$ is minimized by
$\log p(y \mid x) - \tau \log \pi_y$, and every minimizer differs from it by a constant at each
input; so with $\tau = 1$ a classifier that predicts a largest score of a minimizer has the least
balanced error.

Throughout, $K$ is the number of classes, $p(y \mid x) = p(x, y) / \sum_c p(x, c)$, and the
balanced error of a classifier $h : X \to C$ is
$$
\mathrm{BE}(h) = \frac{1}{K} \sum_{y \in C} \frac{1}{\pi_y} \sum_{x : h(x) \ne y} p(x, y).
$$

* `prior`, `balancedError` and `adjustedLoss`: the class priors, the balanced error, and the
  cross-entropy with the logits $f(x, \cdot)$ shifted by $\tau \log \pi$.
* `balancedError_le_iff`: for class priors $\pi_y > 0$, a classifier $h$ has the least balanced
  error exactly when $p(x, y) / \pi_y \le p(x, h(x)) / \pi_{h(x)}$ for all $x$ and $y$.
* `adjustedLoss_minimizer`: for a positive joint law and any real $\tau$, the scores
  $\log p(y \mid x) - \tau \log \pi_y$ minimize the adjusted loss, and all scores with no larger
  loss differ from them by a constant at each input.
* `adjusted_argmax_balanced`: for a positive joint law, a classifier that predicts at every input
  a largest score of a minimizer of the adjusted loss with $\tau = 1$ has the least balanced error.

**Reading.** Take two inputs $u$ and $v$ and two classes with priors $99/100$ and $1/100$, with
$p(v, \mathrm{rare}) = 9/1000$, $p(v, \mathrm{common}) = 11/1000$, $p(u, \mathrm{rare}) = 1/1000$
and $p(u, \mathrm{common}) = 979/1000$. The classifier that predicts the most likely class predicts
the common class everywhere: accuracy $99/100$, balanced error $1/2$. The classifier of least
balanced error predicts the rare class at $v$: accuracy $247/250$, balanced error $1/18$ (tests).
With $\tau = 0$ the adjusted loss is the plain cross-entropy, whose minimizers are the scores
$\log p(y \mid x)$ up to a constant at each input, largest at the most likely class; with
$\tau = 1$ a largest score of a minimizer gives a classifier of least balanced error.

## References

* A. K. Menon, S. Jayasumana, A. S. Rawat, H. Jain, A. Veit and S. Kumar, *Long-tail learning via
  logit adjustment*, International Conference on Learning Representations (2021).
* A. K. Menon, H. Narasimhan, S. Agarwal and S. Chawla, *On the statistical consistency of
  algorithms for binary classification under class imbalance*, International Conference on Machine
  Learning (2013).
-/

@[expose] public section

namespace Cslib.MachineLearning.LogitAdjustment

open Finset Real Cslib.MachineLearning.LogisticRegression
open Cslib.MachineLearning.LatentVariable.BernoulliMixture (sum_mul_log_le_sum_mul_log_div)

variable {X C : Type*} [Fintype X] [Fintype C]

/-- **The class sums of real weights on finite inputs and classes.** For real weights $p(x, y)$ on
pairs of an input and a class, $\pi_y = \sum_x p(x, y)$; when $p$ is a joint law, $\pi_y$ is the
prior probability of the class $y$.

Source: notation introduced here. -/
noncomputable def prior (p : X → C → ℝ) (y : C) : ℝ := ∑ x, p x y

/-- **The balanced error of a classifier for real weights on finite inputs and classes.** For real
weights $p(x, y)$, with $K$ classes and class sums $\pi_y$, and a classifier $h$,
$$
\mathrm{BE}(h) = \frac{1}{K} \sum_{y} \frac{1}{\pi_y} \sum_{x : h(x) \ne y} p(x, y),
$$
which is, for a joint law with positive class priors, the mean over the classes of the probability
of an error given the class. A class with $\pi_y = 0$ contributes $0$, by the convention
$x / 0 = 0$, and the value is $0$ when there is no class.

Source: the balanced error of A. K. Menon, S. Jayasumana, A. S. Rawat, H. Jain, A. Veit and S.
Kumar, *Long-tail learning via logit adjustment*, International Conference on Learning
Representations (2021), written here for real weights on finite inputs and classes. -/
noncomputable def balancedError [DecidableEq C] (p : X → C → ℝ) (h : X → C) : ℝ :=
  (Fintype.card C : ℝ)⁻¹ * ∑ y, (∑ x, if h x = y then 0 else p x y) / prior p y

/-- **The logit-adjusted cross-entropy of scores, for real weights on finite inputs and classes and
a real $\tau$.** For real weights $p(x, y)$ with class sums $\pi_y$ and scores $f(x, y)$,
$$
L_\tau(f) = \sum_{x, y} p(x, y)\, \ell_y\bigl(f(x, \cdot) + \tau \log \pi\bigr),
$$
where $\ell_y(z) = \log \sum_c e^{z_c} - z_y$ is the cross-entropy of class scores $z$ on the
class $y$. The logarithm of $\pi_c$ follows the conventions $\log 0 = 0$ and $\log(-t) = \log t$.

Source: the logit-adjusted loss of A. K. Menon, S. Jayasumana, A. S. Rawat, H. Jain, A. Veit and S.
Kumar, *Long-tail learning via logit adjustment*, International Conference on Learning
Representations (2021), written here for real weights on finite inputs and classes. -/
noncomputable def adjustedLoss (p : X → C → ℝ) (τ : ℝ) (f : X → C → ℝ) : ℝ :=
  ∑ x, ∑ y, p x y * crossEntropy y (fun c => f x c + τ * log (prior p c))

-- Gibbs' inequality for nonnegative weights `c` of positive total, with its equality case.
private lemma gibbs {c w : C → ℝ} (hc : ∀ b, 0 ≤ c b) (hC : 0 < ∑ b, c b) (hw : ∀ b, 0 < w b)
    (hw1 : ∑ b, w b = 1) :
    ∑ b, c b * -log (c b / ∑ b', c b') ≤ ∑ b, c b * -log (w b) ∧
      (∑ b, c b * -log (w b) ≤ ∑ b, c b * -log (c b / ∑ b', c b') →
        w = fun b => c b / ∑ b', c b') := by
  set C := ∑ b', c b' with hCdef
  -- each term of the difference is at most `C w_b - c_b`, strictly unless `w_b = c_b / C`
  have key : ∀ b, c b * (log (w b) - log (c b / C)) ≤ C * w b - c b ∧
      (w b ≠ c b / C → c b * (log (w b) - log (c b / C)) < C * w b - c b) := by
    intro b
    rcases (hc b).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_div, sub_zero]
      exact ⟨by nlinarith [hw b], fun _ => by nlinarith [hw b]⟩
    · have hr : 0 < c b / C := div_pos hpos hC
      have hlog : log (w b) - log (c b / C) = log (w b / (c b / C)) :=
        (log_div (hw b).ne' hr.ne').symm
      have hx : 0 < w b / (c b / C) := div_pos (hw b) hr
      have hmul : c b * (w b / (c b / C) - 1) = C * w b - c b := by
        field_simp
      rw [hlog]
      refine ⟨?_, fun hne => ?_⟩
      · rw [← hmul]
        exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx) (hc b)
      · rw [← hmul]
        refine mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos hx fun h1 => hne ?_) hpos
        rw [div_eq_one_iff_eq hr.ne'] at h1
        exact h1
  have hsum : ∑ b, (C * w b - c b) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, hw1, mul_one, sub_self]
  have hdiff : ∑ b, c b * -log (w b) - ∑ b, c b * -log (c b / C) =
      -∑ b, c b * (log (w b) - log (c b / C)) := by
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun b _ => by ring
  refine ⟨?_, fun hle => ?_⟩
  · have := sum_mul_log_le_sum_mul_log_div hc hC hw hw1
    simp only [mul_neg, sum_neg_distrib]
    linarith
  · by_contra hne
    obtain ⟨b₀, hb₀⟩ := Function.ne_iff.1 hne
    have := sum_lt_sum (fun b (_ : b ∈ univ) => (key b).1) ⟨b₀, mem_univ _, (key b₀).2 hb₀⟩
    linarith

-- The balanced error is one minus the mean over classes of the normalized hits.
private lemma balancedError_eq [Nonempty C] [DecidableEq C] (p : X → C → ℝ)
    (hπ : ∀ y, 0 < prior p y) (h : X → C) :
    balancedError p h = 1 - (Fintype.card C : ℝ)⁻¹ * ∑ x, p x (h x) / prior p (h x) := by
  have hK : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hy : ∀ y, (∑ x, if h x = y then 0 else p x y) / prior p y =
      1 - (∑ x, if h x = y then p x y else 0) / prior p y := fun y => by
    have : (∑ x, if h x = y then 0 else p x y) = prior p y - ∑ x, if h x = y then p x y else 0 := by
      rw [prior, eq_sub_iff_add_eq, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [this, sub_div, div_self (hπ y).ne']
  have hswap : ∑ y, (∑ x, if h x = y then p x y else 0) / prior p y =
      ∑ x, p x (h x) / prior p (h x) := by
    simp_rw [sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp [ite_div]
  rw [balancedError, sum_congr rfl fun y _ => hy y, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one, hswap, mul_sub, inv_mul_cancel₀ hK.ne']

-- The softmax of the logarithms of a positive law is that law.
private lemma softmax_log {q : C → ℝ} (hq : ∀ y, 0 < q y) (hq1 : ∑ y, q y = 1) :
    softmax (fun y => log (q y)) = q := by
  funext y
  simp only [softmax, exp_log (hq _)]
  rw [hq1, div_one]

/-- **For finite inputs and a nonempty finite set of classes with positive priors, the classifiers
of least balanced error are exactly those that predict a class maximizing $p(x, y) / \pi_y$ at
every input.** Let $X$ be a finite set, $C$ a nonempty finite set, $p(x, y)$ real weights with
class priors $\pi_y = \sum_x p(x, y) > 0$ for every class $y$, and $h : X \to C$ a classifier. Then
$\mathrm{BE}(h) \le \mathrm{BE}(h')$ for every classifier $h'$ exactly when
$$
\frac{p(x, y)}{\pi_y} \le \frac{p(x, h(x))}{\pi_{h(x)}}
$$
for every input $x$ and every class $y$; ties are allowed.

Source: in substance in A. K. Menon, H. Narasimhan, S. Agarwal and S. Chawla, *On the statistical
consistency of algorithms for binary classification under class imbalance*, International Conference
on Machine Learning (2013) and in A. K. Menon, S. Jayasumana, A. S. Rawat, H. Jain, A. Veit and S.
Kumar, *Long-tail learning via logit adjustment*, International Conference on Learning
Representations (2021); written here with ties. -/
theorem balancedError_le_iff [Nonempty C] [DecidableEq C] (p : X → C → ℝ)
    (hπ : ∀ y, 0 < prior p y) (h : X → C) :
    (∀ h' : X → C, balancedError p h ≤ balancedError p h') ↔
      ∀ x y, p x y / prior p y ≤ p x (h x) / prior p (h x) := by
  classical
  have hK : (0 : ℝ) < (Fintype.card C : ℝ)⁻¹ := by
    have : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
    positivity
  set g : X → C → ℝ := fun x y => p x y / prior p y with hg
  constructor
  · intro hmin x y
    by_contra hlt
    push Not at hlt
    -- changing the prediction at `x` to `y` raises the sum of the normalized hits
    have hsplit : ∀ k : X → C, ∑ z, g z (k z) = g x (k x) + ∑ z ∈ univ.erase x, g z (k z) :=
      fun k => (add_sum_erase _ _ (mem_univ x)).symm
    have hrest : ∑ z ∈ univ.erase x, g z (Function.update h x y z) =
        ∑ z ∈ univ.erase x, g z (h z) :=
      sum_congr rfl fun z hz => by rw [Function.update_of_ne (ne_of_mem_erase hz)]
    have hgt : ∑ z, g z (h z) < ∑ z, g z (Function.update h x y z) := by
      rw [hsplit h, hsplit (Function.update h x y), hrest, Function.update_self]
      linarith
    have h1 := hmin (Function.update h x y)
    rw [balancedError_eq p hπ, balancedError_eq p hπ] at h1
    have := mul_lt_mul_of_pos_left hgt hK
    simp only [hg] at this
    linarith
  · intro hrule h'
    rw [balancedError_eq p hπ, balancedError_eq p hπ]
    have : ∑ x, p x (h' x) / prior p (h' x) ≤ ∑ x, p x (h x) / prior p (h x) :=
      sum_le_sum fun x _ => hrule x (h' x)
    nlinarith

/-- **For a positive joint law on finite inputs and a nonempty finite set of classes and any real
$\tau$, the logit-adjusted cross-entropy is minimized by the scores
$\log p(y \mid x) - \tau \log \pi_y$, and every minimizer differs from them by a constant at each
input.** Let $X$ be a finite set, $C$ a nonempty finite set, $p(x, y) > 0$ for every $x$ and $y$,
with class priors $\pi_y$ and $p(y \mid x) = p(x, y) / \sum_c p(x, c)$, let $\tau$ be real, and let
$f^*(x, y) = \log p(y \mid x) - \tau \log \pi_y$. Then:

1. $L_\tau(f^*) \le L_\tau(f)$ for all scores $f$;
2. all scores $f$ with $L_\tau(f) \le L_\tau(f^*)$ satisfy, for every input $x$,
   $f(x, y) = f^*(x, y) + b$ for all $y$, for some real $b$ depending on $x$.

Source: in substance in A. K. Menon, S. Jayasumana, A. S. Rawat, H. Jain, A. Veit and S. Kumar,
*Long-tail learning via logit adjustment*, International Conference on Learning Representations
(2021). Derived here: the form of every minimizer, a constant shift at each input. -/
theorem adjustedLoss_minimizer [Nonempty C] (p : X → C → ℝ) (hp : ∀ x y, 0 < p x y) (τ : ℝ) :
    (∀ f : X → C → ℝ, adjustedLoss p τ (fun x y => log (p x y / ∑ c, p x c) - τ * log (prior p y))
      ≤ adjustedLoss p τ f) ∧
    ∀ f : X → C → ℝ, adjustedLoss p τ f ≤
        adjustedLoss p τ (fun x y => log (p x y / ∑ c, p x c) - τ * log (prior p y)) →
      ∀ x, ∃ b : ℝ, ∀ y, f x y = log (p x y / ∑ c, p x c) - τ * log (prior p y) + b := by
  set fs : X → C → ℝ := fun x y => log (p x y / ∑ c, p x c) - τ * log (prior p y) with hfs
  have hP : ∀ x, 0 < ∑ c, p x c := fun x => sum_pos (fun c _ => hp x c) univ_nonempty
  -- the loss at one input, as a cross-entropy against the law `p x`
  have hctx : ∀ (f : X → C → ℝ) x,
      ∑ y, p x y * crossEntropy y (fun c => f x c + τ * log (prior p c)) =
        ∑ y, p x y * -log (softmax (fun c => f x c + τ * log (prior p c)) y) := fun f x =>
    sum_congr rfl fun y _ => by rw [crossEntropy_eq_neg_log_softmax]
  have hsoft : ∀ x,
      softmax (fun c => fs x c + τ * log (prior p c)) = fun y => p x y / ∑ c, p x c := by
    intro x
    have : (fun c => fs x c + τ * log (prior p c)) = fun c => log (p x c / ∑ c', p x c') := by
      funext c
      simp only [hfs]
      ring
    rw [this, softmax_log (fun y => div_pos (hp x y) (hP x))]
    rw [← sum_div, div_self (hP x).ne']
  have hle : ∀ (f : X → C → ℝ) x,
      ∑ y, p x y * crossEntropy y (fun c => fs x c + τ * log (prior p c)) ≤
        ∑ y, p x y * crossEntropy y (fun c => f x c + τ * log (prior p c)) := by
    intro f x
    rw [hctx, hctx, hsoft]
    exact (gibbs (fun y => (hp x y).le) (hP x) (softmax_pos _) (sum_softmax _)).1
  refine ⟨fun f => sum_le_sum fun x _ => hle f x, fun f hf x => ?_⟩
  have heq := (sum_eq_sum_iff_of_le fun x (_ : x ∈ univ) => hle f x).1
    (le_antisymm (sum_le_sum fun x _ => hle f x) hf) x (mem_univ x)
  rw [hctx, hctx, hsoft] at heq
  have hw := (gibbs (fun y => (hp x y).le) (hP x) (softmax_pos _) (sum_softmax _)).2 heq.ge
  refine ⟨logSumExp (fun c => f x c + τ * log (prior p c)), fun y => ?_⟩
  have h1 := log_softmax (fun c => f x c + τ * log (prior p c)) y
  rw [hw] at h1
  simp only at h1
  linarith

/-- **For a positive joint law on finite inputs and a nonempty finite set of classes, a classifier
that predicts a largest score of a minimizer of the logit-adjusted cross-entropy with $\tau = 1$
has the least balanced error.** Let $X$ be a finite set, $C$ a nonempty finite set, $p(x, y) > 0$
for every $x$ and $y$, let $f$ satisfy $L_1(f) \le L_1(g)$ for all scores $g$, and let $h$ be a
classifier with $f(x, y) \le f(x, h(x))$ for all $x$ and $y$. Then
$\mathrm{BE}(h) \le \mathrm{BE}(h')$ for every classifier $h'$.

Source: in substance in A. K. Menon, S. Jayasumana, A. S. Rawat, H. Jain, A. Veit and S. Kumar,
*Long-tail learning via logit adjustment*, International Conference on Learning Representations
(2021). -/
theorem adjusted_argmax_balanced [Nonempty C] [DecidableEq C] (p : X → C → ℝ)
    (hp : ∀ x y, 0 < p x y) (f : X → C → ℝ) (hf : ∀ g, adjustedLoss p 1 f ≤ adjustedLoss p 1 g)
    (h : X → C) (hh : ∀ x y, f x y ≤ f x (h x)) (h' : X → C) :
    balancedError p h ≤ balancedError p h' := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [show h = h' from funext fun x => isEmptyElim x]
  have hP : ∀ x, 0 < ∑ c, p x c := fun x => sum_pos (fun c _ => hp x c) univ_nonempty
  have hπ : ∀ y, 0 < prior p y := fun y => sum_pos (fun x _ => hp x y) univ_nonempty
  have hb := (adjustedLoss_minimizer p hp 1).2 f (hf _)
  refine (balancedError_le_iff p hπ h).2 (fun x y => ?_) h'
  -- the largest score is a largest `log (p(y | x) / π_y)`, hence a largest `p(x, y) / π_y`
  obtain ⟨c, hc⟩ := hb x
  have h1 := hh x y
  rw [hc y, hc (h x)] at h1
  have hlog : log (p x y / (∑ c, p x c) / prior p y) ≤
      log (p x (h x) / (∑ c, p x c) / prior p (h x)) := by
    rw [log_div (div_pos (hp x y) (hP x)).ne' (hπ y).ne',
      log_div (div_pos (hp x (h x)) (hP x)).ne' (hπ (h x)).ne']
    linarith
  rw [log_le_log_iff (div_pos (div_pos (hp x y) (hP x)) (hπ y))
    (div_pos (div_pos (hp x (h x)) (hP x)) (hπ (h x)))] at hlog
  rw [div_div, div_div, mul_comm (∑ c, p x c), mul_comm (∑ c, p x c), ← div_div, ← div_div] at hlog
  exact (div_le_div_iff_of_pos_right (hP x)).1 hlog

end Cslib.MachineLearning.LogitAdjustment
