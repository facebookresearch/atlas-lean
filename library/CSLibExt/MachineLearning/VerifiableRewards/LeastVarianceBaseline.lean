/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Discriminative.LogisticRegression
public import CSLibExt.MachineLearning.VerifiableRewards.RejectionSamplingAndBaseline

/-!
# The constant baseline of least variance for the gradient of a softmax policy

A policy $\pi_\theta$ draws an answer $y$ from finitely many answers and receives the reward $r(y)$.
The score-function estimate $(r(y) - b)\, g(y)$ of the gradient of the mean reward, with the score
$g(y)$, the gradient of $\log \pi_\theta(y)$, and a constant baseline $b$, has the least variance at
$b^* = E[r \|g\|^2]/E\|g\|^2$, with value $0$ when $E\|g\|^2=0$, for every differentiable family of
positive laws (`score`, `optimalBaseline` and `optimalBaseline_spec`). For a softmax policy,
$\pi_\theta$ the softmax of the logits $\theta$ in the Euclidean space, the score of $y$ is $e_y -
\pi$, where $e_y$ is $1$ at $y$ and $0$ elsewhere, with $\|e_y - \pi\|^2 = 1 - 2\pi(y) + \sum_w
\pi(w)^2$. With at least two answers, $b^*$ is the mean of the rewards under the weights $\pi(y)(1 -
2\pi(y) + \sum_w \pi(w)^2)$, whose sum is $1 - \sum_w \pi(w)^2$, positive for two answers or more;
it differs from the mean reward in general (tests). With two answers, $b^* = \pi(1) r(0) + \pi(0)
r(1)$ and the estimate has variance $0$, while the mean baseline leaves the variance
$2\pi(0)\pi(1)(\pi(0) - \pi(1))^2 (r(0) - r(1))^2$.

* `score_softmax`: for a softmax family, the score of $y$ is $e_y - \pi$, of squared norm
  $1 - 2\pi(y) + \sum_w \pi(w)^2$.
* `optimalBaseline_softmax`: for a softmax family on at least two answers, the scores have weighted
  mean square $1 - \sum_w \pi(w)^2 > 0$ and $b^*$ is the mean of the rewards under the weights
  $\pi(y)(1 - 2\pi(y) + \sum_w \pi(w)^2)$.
* `two_answers`: for a softmax family on two answers, $b^* = \pi(1) r(0) + \pi(0) r(1)$, the
  variance at $b^*$ is $0$, and the mean baseline leaves the variance
  $2\pi(0)\pi(1)(\pi(0) - \pi(1))^2 (r(0) - r(1))^2$.

**Reading.** For the softmax law $(1/2, 1/4, 1/4)$ and the rewards $(0, 1, 0)$, the baseline of
least variance is $7/20$, while the mean reward is $1/4$. For two answers of probabilities $1/4$ and
$3/4$ and the rewards $1$ and $0$, it is $3/4$, and the mean baseline $1/4$ leaves the variance
$3/32$ (tests).

## References

* L. Weaver and N. Tao, *The Optimal Reward Baseline for Gradient-Based Reinforcement Learning*,
  UAI, 2001.
* E. Greensmith, P. L. Bartlett and J. Baxter, *Variance Reduction Techniques for Gradient Estimates
  in Reinforcement Learning*, Journal of Machine Learning Research 5, 2004.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.LeastVarianceBaseline

open Finset Cslib.MachineLearning.RejectionSamplingAndBaseline
open Real (log softmax)
open scoped Gradient

variable {X Y : Type*} [Fintype Y]

-- the gradient of `log π(y)` in the logits is `e_y − π`
private theorem hasGradientAt_log_softmax [DecidableEq Y] (z : EuclideanSpace ℝ Y) (y : Y) :
    HasGradientAt (fun u : EuclideanSpace ℝ Y => log (softmax (WithLp.ofLp u) y))
      (WithLp.toLp 2 (Pi.single y 1 - softmax (WithLp.ofLp z))) z := by
  have : Nonempty Y := ⟨y⟩
  have h := (hasGradientAt_iff_hasFDerivAt.1
    (LogisticRegression.hasGradientAt_crossEntropy y (WithLp.ofLp z))).neg
  have e : (fun u : EuclideanSpace ℝ Y => log (softmax (WithLp.ofLp u) y)) =
      fun u => -LogisticRegression.crossEntropy y (WithLp.ofLp u) := by
    funext u; rw [LogisticRegression.crossEntropy_eq_neg_log_softmax, neg_neg]
  rw [e, hasGradientAt_iff_hasFDerivAt]
  simp only [WithLp.toLp_ofLp] at h
  convert h using 1
  rw [← map_neg, ← WithLp.toLp_neg, neg_sub]

/-- **For a softmax family with Euclidean logit parameters, the score of $y$ is $e_y - \pi$, of
squared norm $1 - 2\pi(y) + \sum_w \pi(w)^2$.** Let $p$ be a family of laws $\pi_\theta$ on a finite
set of answers, indexed by the logits $\theta$ in the Euclidean space, with $\pi_\theta$ the softmax
of $\theta$ at a prompt $x$. For logits $\theta$ and an answer $y$, the score, the gradient of
$\log \pi_\theta(y)$ at $\theta$, is $e_y - \pi_\theta$, where $e_y$ is $1$ at $y$ and $0$
elsewhere, and its squared norm is $1 - 2\pi_\theta(y) + \sum_w \pi_\theta(w)^2$.

Source: derived here. -/
theorem score_softmax [DecidableEq Y] {p : EuclideanSpace ℝ Y → X → PMF Y} {x : X}
    (hp : ∀ θ y, (p θ x y).toReal = softmax (WithLp.ofLp θ) y) (θ : EuclideanSpace ℝ Y) (y : Y) :
    score p x θ y = WithLp.toLp 2 (Pi.single y 1 - softmax (WithLp.ofLp θ)) ∧
    ‖score p x θ y‖ ^ 2 =
      1 - 2 * softmax (WithLp.ofLp θ) y + ∑ w, softmax (WithLp.ofLp θ) w ^ 2 := by
  have hs : score p x θ y = WithLp.toLp 2 (Pi.single y 1 - softmax (WithLp.ofLp θ)) := by
    unfold score
    have e : (fun θ' => log (p θ' x y).toReal) =
        fun u : EuclideanSpace ℝ Y => log (softmax (WithLp.ofLp u) y) := by
      funext u; rw [hp]
    rw [e]
    exact (hasGradientAt_log_softmax θ y).gradient
  refine ⟨hs, ?_⟩
  rw [hs, EuclideanSpace.norm_sq_eq]
  simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs, sub_sq,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.single_apply]
  simp [Finset.sum_ite_eq']

/-- **For a softmax family with Euclidean logit parameters on at least two answers, the scores have
weighted mean square $1 - \sum_w \pi(w)^2 > 0$ and $b^*$ is the mean of the rewards under the
weights $\pi(y)(1 - 2\pi(y) + \sum_w \pi(w)^2)$.** Let $p$ be a family of laws $\pi_\theta$ on a
finite set of answers, indexed by the logits $\theta$ in the Euclidean space, with $\pi_\theta$ the
softmax of $\theta$ at a prompt $x$. Assume at least two answers, and let $r$ be a reward. For
logits $\theta$, with $\pi = \pi_\theta$: $\sum_y \pi(y) \|g(y)\|^2 = 1 - \sum_w \pi(w)^2$ for the
scores $g(y)$; this number is positive; and the baseline of least variance is
$b^* = \sum_y \pi(y)(1 - 2\pi(y) + \sum_w \pi(w)^2) r(x, y) / (1 - \sum_w \pi(w)^2)$.

Source: derived here; the baseline of least variance is that of L. Weaver and N. Tao, *The Optimal
Reward Baseline for Gradient-Based Reinforcement Learning*, UAI, 2001, and E. Greensmith, P. L.
Bartlett and J. Baxter, *Variance Reduction Techniques for Gradient Estimates in Reinforcement
Learning*, Journal of Machine Learning Research 5, 2004, in substance. -/
theorem optimalBaseline_softmax [Nontrivial Y] {p : EuclideanSpace ℝ Y → X → PMF Y}
    {x : X} (hp : ∀ θ y, (p θ x y).toReal = softmax (WithLp.ofLp θ) y) (r : X → Y → ℝ)
    (θ : EuclideanSpace ℝ Y) :
    ∑ y, (p θ x y).toReal * ‖score p x θ y‖ ^ 2 = 1 - ∑ w, softmax (WithLp.ofLp θ) w ^ 2 ∧
    0 < 1 - ∑ w, softmax (WithLp.ofLp θ) w ^ 2 ∧
    optimalBaseline p r x θ = (∑ y, softmax (WithLp.ofLp θ) y *
        (1 - 2 * softmax (WithLp.ofLp θ) y + ∑ w, softmax (WithLp.ofLp θ) w ^ 2) * r x y) /
      (1 - ∑ w, softmax (WithLp.ofLp θ) w ^ 2) := by
  let _ : DecidableEq Y := (Fintype.equivFin Y).decidableEq
  have hn : ∀ y, ‖score p x θ y‖ ^ 2 =
      1 - 2 * softmax (WithLp.ofLp θ) y + ∑ w, softmax (WithLp.ofLp θ) w ^ 2 :=
    fun y => (score_softmax hp θ y).2
  have h1 : ∑ y, (p θ x y).toReal * ‖score p x θ y‖ ^ 2 =
      1 - ∑ w, softmax (WithLp.ofLp θ) w ^ 2 := by
    simp only [hp, hn, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Real.sum_softmax, mul_one]
    have : ∑ x, softmax (WithLp.ofLp θ) x * (2 * softmax (WithLp.ofLp θ) x) =
        2 * ∑ w, softmax (WithLp.ofLp θ) w ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [this]
    ring
  have hpos : 0 < 1 - ∑ w, softmax (WithLp.ofLp θ) w ^ 2 := by
    obtain ⟨y₀, y₁, hne⟩ := exists_pair_ne Y
    have hlt : ∀ y, softmax (WithLp.ofLp θ) y < 1 := by
      intro y
      obtain ⟨w, hw⟩ : ∃ w, w ≠ y := by
        by_cases h : y₀ = y
        · exact ⟨y₁, fun h' => hne (h.trans h'.symm)⟩
        · exact ⟨y₀, h⟩
      have h1 := Real.sum_softmax (WithLp.ofLp θ)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)] at h1
      have : softmax (WithLp.ofLp θ) w ≤ ∑ x ∈ Finset.univ.erase y, softmax (WithLp.ofLp θ) x :=
        Finset.single_le_sum (fun x _ => (Real.softmax_pos _ x).le)
          (Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩)
      linarith [Real.softmax_pos (WithLp.ofLp θ) w]
    have : ∑ w, softmax (WithLp.ofLp θ) w ^ 2 < ∑ w, softmax (WithLp.ofLp θ) w :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun w _ => by
        have h0 := Real.softmax_pos (WithLp.ofLp θ) w
        have h1 := hlt w
        nlinarith
    rw [Real.sum_softmax] at this
    linarith
  refine ⟨h1, hpos, ?_⟩
  rw [optimalBaseline, h1]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hp, hn]
  ring

-- the probabilities of a softmax family are differentiable in the logits
private theorem differentiableAt_softmax {p : EuclideanSpace ℝ Y → X → PMF Y} {x : X}
    (hp : ∀ θ y, (p θ x y).toReal = softmax (WithLp.ofLp θ) y) (θ : EuclideanSpace ℝ Y) (y : Y) :
    DifferentiableAt ℝ (fun θ' => (p θ' x y).toReal) θ := by
  let _ : DecidableEq Y := (Fintype.equivFin Y).decidableEq
  have : Nonempty Y := ⟨y⟩
  have e : (fun θ' => (p θ' x y).toReal) =
      fun u : EuclideanSpace ℝ Y => Real.exp (log (softmax (WithLp.ofLp u) y)) := by
    funext u; rw [hp, Real.exp_log (Real.softmax_pos _ y)]
  rw [e]
  have h : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ Y => log (softmax (WithLp.ofLp u) y)) θ :=
    (hasGradientAt_log_softmax θ y).hasFDerivAt.differentiableAt
  exact h.exp

/-- **For a softmax family with Euclidean logit parameters on two answers, $b^* = \pi(1) r(0) +
\pi(0) r(1)$, the variance at $b^*$ is $0$, and the mean baseline leaves the variance
$2\pi(0)\pi(1)(\pi(0) - \pi(1))^2 (r(0) - r(1))^2$.** Let $p$ be a family of laws $\pi_\theta$ on a
finite set of answers, indexed by the logits $\theta$ in the Euclidean space, with $\pi_\theta$ the
softmax of $\theta$ at a prompt $x$. Assume the answers are $0$ and $1$, and let $r$ be a reward.
For logits $\theta$, with $\pi = \pi_\theta$ and the mean reward
$J = \pi(0) r(x, 0) + \pi(1) r(x, 1)$, whose gradient is the mean of every estimate
$(r(x, y) - b) g(y)$: the baseline of least variance is $\pi(1) r(x, 0) + \pi(0) r(x, 1)$; the
estimate with this baseline has variance $0$; and the estimate with the baseline $J$ has the
variance $2\pi(0)\pi(1)(\pi(0) - \pi(1))^2 (r(x, 0) - r(x, 1))^2$.

Source: derived here. -/
theorem two_answers {p : EuclideanSpace ℝ (Fin 2) → X → PMF (Fin 2)} {x : X}
    (hp : ∀ θ y, (p θ x y).toReal = softmax (WithLp.ofLp θ) y) (r : X → Fin 2 → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    optimalBaseline p r x θ =
      softmax (WithLp.ofLp θ) 1 * r x 0 + softmax (WithLp.ofLp θ) 0 * r x 1 ∧
    ∑ y, (p θ x y).toReal * ‖(r x y - optimalBaseline p r x θ) • score p x θ y -
      ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ‖ ^ 2 = 0 ∧
    ∑ y, (p θ x y).toReal * ‖(r x y - ∑ w, (p θ x w).toReal * r x w) • score p x θ y -
      ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ‖ ^ 2 =
      2 * softmax (WithLp.ofLp θ) 0 * softmax (WithLp.ofLp θ) 1 *
        (softmax (WithLp.ofLp θ) 0 - softmax (WithLp.ofLp θ) 1) ^ 2 * (r x 0 - r x 1) ^ 2 := by
  have hpos : ∀ y, 0 < p θ x y := fun y => by
    have h := Real.softmax_pos (WithLp.ofLp θ) y
    rw [← hp] at h
    exact ENNReal.toReal_pos_iff.1 h |>.1
  have hdiff := differentiableAt_softmax hp θ
  obtain ⟨-, hvar, -⟩ := optimalBaseline_spec p r x hpos hdiff
  have hgrad := PMF.gradient_sum_toReal_mul (fun θ => p θ x) (r x) hpos hdiff
  have hsc : ∀ y, score p x θ y = WithLp.toLp 2 (Pi.single y 1 - softmax (WithLp.ofLp θ)) :=
    fun y => (score_softmax hp θ y).1
  have hsum := Real.sum_softmax (WithLp.ofLp θ)
  rw [Fin.sum_univ_two] at hsum
  have h1 : softmax (WithLp.ofLp θ) 1 = 1 - softmax (WithLp.ofLp θ) 0 := by linarith
  have hn0 := (score_softmax hp θ 0).2
  have hn1 := (score_softmax hp θ 1).2
  rw [Fin.sum_univ_two] at hn0 hn1
  have hb : optimalBaseline p r x θ =
      softmax (WithLp.ofLp θ) 1 * r x 0 + softmax (WithLp.ofLp θ) 0 * r x 1 := by
    have h0 := Real.softmax_pos (WithLp.ofLp θ) 0
    have h1' := Real.softmax_pos (WithLp.ofLp θ) 1
    rw [(optimalBaseline_softmax hp r θ).2.2, Fin.sum_univ_two, Fin.sum_univ_two]
    have hd : 1 - (softmax (WithLp.ofLp θ) 0 ^ 2 + softmax (WithLp.ofLp θ) 1 ^ 2) ≠ 0 := by
      rw [h1]; nlinarith
    rw [div_eq_iff hd, h1]
    ring
  have hM : ‖∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ‖ ^ 2 =
      2 * softmax (WithLp.ofLp θ) 0 ^ 2 * softmax (WithLp.ofLp θ) 1 ^ 2 * (r x 0 - r x 1) ^ 2 := by
    have e : ∀ y, ∇ (fun θ' => Real.log (p θ' x y).toReal) θ = score p x θ y := fun y => rfl
    rw [hgrad]
    simp only [e]
    simp only [hsc]
    simp only [hp]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, WithLp.toLp_sub, PiLp.toLp_single, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, PiLp.single_eq_same, smul_eq_mul, ne_eq, zero_ne_one, not_false_eq_true,
      PiLp.single_eq_of_ne, zero_sub, mul_neg, Real.norm_eq_abs, sq_abs, one_ne_zero]
    rw [h1]
    ring
  have hsq : ∀ b : ℝ, ∑ y, (p θ x y).toReal * ‖(r x y - b) • score p x θ y‖ ^ 2 =
      softmax (WithLp.ofLp θ) 0 * (r x 0 - b) ^ 2 *
          (1 - 2 * softmax (WithLp.ofLp θ) 0 +
            (softmax (WithLp.ofLp θ) 0 ^ 2 + softmax (WithLp.ofLp θ) 1 ^ 2)) +
        softmax (WithLp.ofLp θ) 1 * (r x 1 - b) ^ 2 *
          (1 - 2 * softmax (WithLp.ofLp θ) 1 +
            (softmax (WithLp.ofLp θ) 0 ^ 2 + softmax (WithLp.ofLp θ) 1 ^ 2)) := by
    intro b
    rw [Fin.sum_univ_two, norm_smul, norm_smul, mul_pow, mul_pow, hn0, hn1, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, hp, hp]
    ring
  refine ⟨hb, ?_, ?_⟩
  · rw [hvar, hsq, hM, hb, h1]
    ring
  · rw [hvar, hsq, hM, Fin.sum_univ_two, hp, hp, h1]
    ring

end Cslib.MachineLearning.VerifiableRewards.LeastVarianceBaseline
