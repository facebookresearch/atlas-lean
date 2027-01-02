/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.ClassificationCalibration
public import CSLibExt.MachineLearning.Discriminative.LogisticRegression
import MathlibExt.InformationTheory.Pinsker
import MathlibExt.Analysis.SpecialFunctions.SigmoidLogOdds
import Mathlib.Tactic

/-!
# Excess classification error bounded by the excess hinge, squared and logistic risks

For a score $f$ on a finite set of inputs with weights $P(x) \ge 0$ and probabilities
$\eta(x) \in [0, 1]$ of the label $1$, the excess classification error of the sign of $f$, for every
way of deciding at $f(x) = 0$, is at most its excess hinge risk. With weights of total at most $1$
it is also at most the square root of its excess squared risk for the loss $(1 - t)^2$ and at most
the square root of twice its excess logistic risk. So a bound on one of these surrogate risks gives
a bound on the classification error. For one input on the wrong side $f(x) (2\eta(x) - 1) \le 0$,
the excess conditional hinge, squared and logistic risks are at least $|2\eta - 1|$, $(2\eta - 1)^2$
and $(2\eta - 1)^2/2$.

* `excessError`, `excessRisk`: the excess classification error and the excess risk for a loss;
  `excess_le_of_decision`: the excess error bounds every way of deciding at $f(x) = 0$.
* `abs_le_hinge`, `sq_le_square`, `sq_le_logistic`: the bounds for one input on the wrong side.
* `excessError_le_hinge`: the excess error is at most the excess hinge risk.
* `excessError_le_sqrt_square`, `excessError_le_sqrt_logistic`: with weights of total at most $1$,
  it is at most $\sqrt{R}$ and $\sqrt{2R}$ for the excess squared and logistic risks $R$.

**Reading.** With one input of weight $1$, $\eta = 3/4$ and $f = -1$, the excess classification
error is $1/2$, so the excess hinge risk is at least $1/2$, the excess squared risk at least $1/4$
and the excess logistic risk at least $1/8$. With $f = 0$ the worse decision, the label $0$, has the
excess $1/2$ and the decision for the label $1$ has none; an input with $\eta = 1/2$ contributes
nothing (tests).

## References

* T. Zhang, *Statistical behavior and consistency of classification methods based on convex risk
  minimization*, Annals of Statistics 32 (2004), 56–85.
* P. L. Bartlett, M. I. Jordan and J. D. McAuliffe, *Convexity, classification, and risk bounds*,
  Journal of the American Statistical Association 101 (2006), 138–156.
-/

@[expose] public section

namespace Cslib.MachineLearning.SurrogateExcessRisk

open Real Filter Topology
open Cslib.MachineLearning.ClassificationCalibration Cslib.MachineLearning.LogisticRegression

variable {X : Type*} [Fintype X]

/-- **Excess classification error of the sign of a score.** For a finite set of inputs with weights
$P(x) \ge 0$, probabilities $\eta(x) \in [0, 1]$ of the label $1$ given $x$ and a real score $f$,
the sum $\sum_x P(x) |2\eta(x) - 1|$ over the inputs with $f(x) (2\eta(x) - 1) \le 0$: the excess
error of deciding the label $1$ where $f(x) > 0$ and the label $0$ where $f(x) < 0$, with the worse
label where $f(x) = 0$. It bounds the excess error of every way of deciding at $f(x) = 0$.

Source: in substance, the excess risk of P. L. Bartlett, M. I. Jordan and J. D. McAuliffe,
*Convexity, classification, and risk bounds*, Journal of the American Statistical Association 101
(2006), 138–156, Section 2. -/
noncomputable def excessError (P η f : X → ℝ) : ℝ :=
  ∑ x, P x * |2 * η x - 1| * if f x * (2 * η x - 1) ≤ 0 then 1 else 0

/-- **For every way of deciding at a score $0$, the excess error of a decision is at most the term
of the excess classification error.** For $\eta \in [0, 1]$, a real score $a$ and a probability
$q \in [0, 1]$ of deciding the label $1$, with $q = 1$ when $a > 0$ and $q = 0$ when $a < 0$, the
excess error $\eta (1 - q) + (1 - \eta) q - \min(\eta, 1 - \eta)$ over the best decision is at most
$|2\eta - 1|$ when $a (2\eta - 1) \le 0$, and at most $0$ otherwise.

Source: in substance, P. L. Bartlett, M. I. Jordan and J. D. McAuliffe, *Convexity, classification,
and risk bounds*, Journal of the American Statistical Association 101 (2006), 138–156, Section 2;
derived here: this statement. -/
theorem excess_le_of_decision {η q a : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hpos : 0 < a → q = 1) (hneg : a < 0 → q = 0) :
    η * (1 - q) + (1 - η) * q - min η (1 - η) ≤
      |2 * η - 1| * if a * (2 * η - 1) ≤ 0 then 1 else 0 := by
  obtain ⟨hη0, hη1⟩ := hη
  obtain ⟨hq0, hq1⟩ := hq
  split_ifs with h
  · rw [mul_one]
    rcases le_total η (1 / 2) with hh | hh
    · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]
      nlinarith
    · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]
      nlinarith
  · rw [mul_zero]
    push Not at h
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have hη' : η < 1 / 2 := by nlinarith
      rw [hneg ha, min_eq_left (by linarith)]
      linarith
    · simp [ha] at h
    · have hη' : 1 / 2 < η := by nlinarith
      rw [hpos ha, min_eq_right (by linarith)]
      linarith

/-- **Excess risk of a score for a loss.** For a finite set of inputs with weights $P(x) \ge 0$,
probabilities $\eta(x) \in [0, 1]$ of the label $1$ given $x$ and a real score $f$, and a loss
$\varphi$, the sum $\sum_x P(x) (C_{\eta(x)}(f(x)) - H(\eta(x)))$. Here, for $\eta \in [0, 1]$,
$C_\eta(\alpha) = \eta \varphi(\alpha) + (1 - \eta) \varphi(-\alpha)$ is the conditional risk of the
prediction $\alpha$ for the loss $\varphi$ and $H(\eta) = \inf_\alpha C_\eta(\alpha)$ the optimal
one: an infimum for a loss bounded below, and $0$ by the convention of Lean for the infimum of a set
of reals not bounded below.

Source: in substance, the excess $\varphi$-risk of P. L. Bartlett, M. I. Jordan and J. D. McAuliffe,
*Convexity, classification, and risk bounds*, Journal of the American Statistical Association 101
(2006), 138–156, Section 2. -/
noncomputable def excessRisk (φ : ℝ → ℝ) (P η f : X → ℝ) : ℝ :=
  ∑ x, P x * (condRisk φ (η x) (f x) - optRisk φ (η x))

-- The optimal conditional risk is at most the conditional risk at every prediction.
private lemma optRisk_le {φ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ φ t) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (α : ℝ) : optRisk φ η ≤ condRisk φ η α :=
  ciInf_le ⟨0, by rintro _ ⟨β, rfl⟩; exact condRisk_nonneg h0 hη β⟩ α

/-- **On the wrong side, the excess conditional hinge risk is at least $|2\eta - 1|$.** For
$\eta \in [0, 1]$ and a real $\alpha$ with $\alpha (2\eta - 1) \le 0$, the hinge loss
$\varphi(t) = \max(0, 1 - t)$ satisfies $C_\eta(\alpha) - H(\eta) \ge |2\eta - 1|$. Here, for
$\eta \in [0, 1]$, $C_\eta(\alpha) = \eta \varphi(\alpha) + (1 - \eta) \varphi(-\alpha)$ is the
conditional risk of the prediction $\alpha$ for the loss $\varphi$ and
$H(\eta) = \inf_\alpha C_\eta(\alpha)$ the optimal one.

Source: in substance, T. Zhang, *Statistical behavior and consistency of classification methods
based on convex risk minimization*, Annals of Statistics 32 (2004), 56–85, and P. L. Bartlett, M. I.
Jordan and J. D. McAuliffe, *Convexity, classification, and risk bounds*, Journal of the American
Statistical Association 101 (2006), 138–156. -/
theorem abs_le_hinge {η α : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) (hα : α * (2 * η - 1) ≤ 0) :
    |2 * η - 1| ≤
      condRisk (fun t => max 0 (1 - t)) η α - optRisk (fun t => max 0 (1 - t)) η := by
  have h0 : ∀ t : ℝ, 0 ≤ max 0 (1 - t) := fun t => le_max_left _ _
  have hH : optRisk (fun t => max 0 (1 - t)) η ≤ 1 - |2 * η - 1| := by
    rcases le_total (1 / 2) η with h | h
    · refine (optRisk_le h0 hη 1).trans (le_of_eq ?_)
      rw [abs_of_nonneg (by linarith)]
      simp only [condRisk, sub_self, max_self]
      rw [max_eq_right (by norm_num)]
      ring
    · refine (optRisk_le h0 hη (-1)).trans (le_of_eq ?_)
      rw [abs_of_nonpos (by linarith)]
      simp only [condRisk, neg_neg, sub_self, max_self]
      rw [max_eq_right (by norm_num)]
      ring
  have hC : 1 ≤ condRisk (fun t => max 0 (1 - t)) η α := by
    simp only [condRisk]
    have h1 := le_max_right 0 (1 - α)
    have h2 := le_max_right 0 (1 - -α)
    nlinarith [hη.1, hη.2]
  linarith

/-- **On the wrong side, the excess conditional squared risk is at least $(2\eta - 1)^2$.** For
$\eta \in [0, 1]$ and a real $\alpha$ with $\alpha (2\eta - 1) \le 0$, the squared loss
$\varphi(t) = (1 - t)^2$ satisfies $C_\eta(\alpha) - H(\eta) \ge (2\eta - 1)^2$. Here, for
$\eta \in [0, 1]$, $C_\eta(\alpha) = \eta \varphi(\alpha) + (1 - \eta) \varphi(-\alpha)$ is the
conditional risk of the prediction $\alpha$ for the loss $\varphi$ and
$H(\eta) = \inf_\alpha C_\eta(\alpha)$ the optimal one.

Source: in substance, T. Zhang, *Statistical behavior and consistency of classification methods
based on convex risk minimization*, Annals of Statistics 32 (2004), 56–85, and P. L. Bartlett, M. I.
Jordan and J. D. McAuliffe, *Convexity, classification, and risk bounds*, Journal of the American
Statistical Association 101 (2006), 138–156. -/
theorem sq_le_square {η α : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) (hα : α * (2 * η - 1) ≤ 0) :
    (2 * η - 1) ^ 2 ≤ condRisk (fun t => (1 - t) ^ 2) η α - optRisk (fun t => (1 - t) ^ 2) η := by
  have hH := optRisk_le (fun t => sq_nonneg (1 - t)) hη (2 * η - 1)
  have key : condRisk (fun t => (1 - t) ^ 2) η α - condRisk (fun t => (1 - t) ^ 2) η (2 * η - 1) =
      (α - (2 * η - 1)) ^ 2 := by
    simp only [condRisk]; ring
  nlinarith [sq_nonneg α]

-- The two log-losses as logarithms of the logistic function.
private lemma logLoss_true_eq (α : ℝ) : logLoss true α = -log (sigmoid α) := by
  rw [logLoss_eq_neg_log, bernoulliDist_weights, unitInterval.coe_sigmoid]; rfl

private lemma logLoss_true_neg (α : ℝ) : logLoss true (-α) = -log (1 - sigmoid α) := by
  rw [logLoss_true_eq, sigmoid_neg]

-- The logistic optimal risk is at most the binary entropy.
private lemma optRisk_logistic_le {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    optRisk (logLoss true) η ≤ -(η * log η) - (1 - η) * log (1 - η) := by
  have h0 : ∀ t, 0 ≤ logLoss true t := fun t => by
    rw [logLoss_true_eq]; exact neg_nonneg.2 (log_nonpos (sigmoid_nonneg t) (sigmoid_le_one t))
  rcases eq_or_lt_of_le hη.1 with h | h
  · -- η = 0: the risk at α tends to 0 as α → -∞
    subst h
    have ht : Tendsto (fun α => condRisk (logLoss true) 0 α) atBot (𝓝 0) := by
      have : Tendsto (fun α => -log (1 - sigmoid α)) atBot (𝓝 (-log (1 - 0))) :=
        ((continuousAt_log (by norm_num)).tendsto.comp
          (tendsto_sigmoid_atBot.const_sub 1)).neg
      simpa [condRisk, logLoss_true_neg] using this
    have := ge_of_tendsto ht (Eventually.of_forall fun α => optRisk_le h0 hη α)
    simpa using this
  rcases eq_or_lt_of_le hη.2 with h' | h'
  · -- η = 1: the risk at α tends to 0 as α → +∞
    subst h'
    have ht : Tendsto (fun α => condRisk (logLoss true) 1 α) atTop (𝓝 0) := by
      have : Tendsto (fun α => -log (sigmoid α)) atTop (𝓝 (-log 1)) :=
        ((continuousAt_log (by norm_num)).tendsto.comp tendsto_sigmoid_atTop).neg
      simpa [condRisk, logLoss_true_eq] using this
    have := ge_of_tendsto ht (Eventually.of_forall fun α => optRisk_le h0 hη α)
    simpa using this
  · -- 0 < η < 1: the risk at the log odds is the binary entropy
    refine (optRisk_le h0 hη (log η - log (1 - η))).trans (le_of_eq ?_)
    have hs : sigmoid (log η - log (1 - η)) = η := by
      rw [sigmoid_log_sub_log h (by linarith)]; field_simp; ring
    simp only [condRisk]
    rw [logLoss_true_neg, logLoss_true_eq, hs]
    ring

/-- **On the wrong side, the excess conditional logistic risk is at least $(2\eta - 1)^2/2$.** For
$\eta \in [0, 1]$ and a real $\alpha$ with $\alpha (2\eta - 1) \le 0$, the logistic loss
$\varphi(t) = \log(1 + e^{-t})$ satisfies $C_\eta(\alpha) - H(\eta) \ge (2\eta - 1)^2/2$. Here, for
$\eta \in [0, 1]$, $C_\eta(\alpha) = \eta \varphi(\alpha) + (1 - \eta) \varphi(-\alpha)$ is the
conditional risk of the prediction $\alpha$ for the loss $\varphi$ and
$H(\eta) = \inf_\alpha C_\eta(\alpha)$ the optimal one.

Source: in substance, T. Zhang, *Statistical behavior and consistency of classification methods
based on convex risk minimization*, Annals of Statistics 32 (2004), 56–85, and P. L. Bartlett, M. I.
Jordan and J. D. McAuliffe, *Convexity, classification, and risk bounds*, Journal of the American
Statistical Association 101 (2006), 138–156. -/
theorem sq_le_logistic {η α : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) (hα : α * (2 * η - 1) ≤ 0) :
    (2 * η - 1) ^ 2 / 2 ≤ condRisk (logLoss true) η α - optRisk (logLoss true) η := by
  have hH := optRisk_logistic_le hη
  set s := sigmoid α with hs
  have hs0 : 0 < s := sigmoid_pos α
  have hs1 : s < 1 := sigmoid_lt_one α
  have hP := MathlibExt.InformationTheory.Pinsker.binary_pinsker_of_mem_Icc hη.1 hη.2 hs0 hs1
  have hC : condRisk (logLoss true) η α - (-(η * log η) - (1 - η) * log (1 - η)) =
      η * log (η / s) + (1 - η) * log ((1 - η) / (1 - s)) := by
    simp only [condRisk]
    rw [logLoss_true_neg, logLoss_true_eq, ← hs]
    have e1 : η * log (η / s) = η * log η - η * log s := by
      rcases eq_or_ne η 0 with h | h
      · simp [h]
      · rw [log_div h hs0.ne']; ring
    have e2 : (1 - η) * log ((1 - η) / (1 - s)) =
        (1 - η) * log (1 - η) - (1 - η) * log (1 - s) := by
      rcases eq_or_ne (1 - η) 0 with h | h
      · simp [h]
      · rw [log_div h (by linarith)]; ring
    rw [e1, e2]; ring
  -- on the wrong side, `σ(α)` is at least as far from `η` as `1/2` is
  have hside : (2 * η - 1) ^ 2 / 4 ≤ (η - s) ^ 2 := by
    rcases lt_trichotomy η (1 / 2) with h | h | h
    · have hα0 : 0 ≤ α := by nlinarith
      have : 1 / 2 ≤ s := by
        have := sigmoid_le hα0
        rw [sigmoid_zero] at this
        rw [hs]; linarith
      nlinarith
    · subst h; nlinarith [sq_nonneg (1 / 2 - s)]
    · have hα0 : α ≤ 0 := by nlinarith
      have : s ≤ 1 / 2 := by
        have := sigmoid_le hα0
        rw [sigmoid_zero] at this
        rw [hs]; linarith
      nlinarith
  linarith

-- A pointwise bound on the wrong side gives a bound by the excess risk.
private lemma sum_le_excessRisk {φ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ φ t) {P η : X → ℝ}
    (hP : ∀ x, 0 ≤ P x) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (f : X → ℝ) (c : ℝ → ℝ)
    (hc : ∀ η α : ℝ, η ∈ Set.Icc (0 : ℝ) 1 → α * (2 * η - 1) ≤ 0 →
      c η ≤ condRisk φ η α - optRisk φ η) :
    ∑ x, P x * c (η x) * (if f x * (2 * η x - 1) ≤ 0 then 1 else 0) ≤ excessRisk φ P η f := by
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h
  · rw [mul_one]
    exact mul_le_mul_of_nonneg_left (hc _ _ (hη x) h) (hP x)
  · rw [mul_zero]
    exact mul_nonneg (hP x) (sub_nonneg.2 (optRisk_le h0 (hη x) _))

-- The square of the excess error is at most the weighted mass of `(2η - 1)²` on the wrong side.
private lemma sq_excessError_le {P η : X → ℝ} (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x ≤ 1)
    (f : X → ℝ) :
    excessError P η f ^ 2 ≤
      ∑ x, P x * (2 * η x - 1) ^ 2 * (if f x * (2 * η x - 1) ≤ 0 then 1 else 0) := by
  set a : X → ℝ := fun x => |2 * η x - 1| * if f x * (2 * η x - 1) ≤ 0 then 1 else 0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => √(P x)) (fun x => √(P x) * a x)
  have h1 : ∀ x, √(P x) * (√(P x) * a x) = P x * a x := fun x => by
    rw [← mul_assoc, Real.mul_self_sqrt (hP x)]
  have h2 : ∀ x, √(P x) ^ 2 = P x := fun x => Real.sq_sqrt (hP x)
  have h3 : ∀ x, (√(P x) * a x) ^ 2 =
      P x * (2 * η x - 1) ^ 2 * (if f x * (2 * η x - 1) ≤ 0 then 1 else 0) := fun x => by
    rw [mul_pow, h2]
    simp only [a]
    split_ifs <;> simp [sq_abs]
  simp only [h1, h2, h3] at hcs
  have hnn : 0 ≤ ∑ x, P x * (2 * η x - 1) ^ 2 * (if f x * (2 * η x - 1) ≤ 0 then 1 else 0) :=
    Finset.sum_nonneg fun x _ => by have := hP x; split_ifs <;> positivity
  have he : excessError P η f = ∑ x, P x * a x := by
    simp only [excessError, a, mul_assoc]
  rw [he]
  nlinarith

-- The excess classification error is nonnegative.
private lemma excessError_nonneg {P η : X → ℝ} (hP : ∀ x, 0 ≤ P x) (f : X → ℝ) :
    0 ≤ excessError P η f :=
  Finset.sum_nonneg fun x _ => by have := hP x; split_ifs <;> positivity

/-- **For every way of deciding at $f(x) = 0$, the excess classification error of the sign of a
score is at most its excess hinge risk.** For a finite set of inputs with weights $P(x) \ge 0$,
probabilities $\eta(x) \in [0, 1]$ of the label $1$ given $x$ and a real score $f$, the excess
classification error of the sign of $f$, with every input where $f(x) = 0$ counted as decided
wrongly, is at most $\sum_x P(x) (C_{\eta(x)}(f(x)) - H(\eta(x)))$ for the hinge loss
$\varphi(t) = \max(0, 1 - t)$. Here, for $\eta \in [0, 1]$,
$C_\eta(\alpha) = \eta \varphi(\alpha) + (1 - \eta) \varphi(-\alpha)$ is the conditional risk of the
prediction $\alpha$ for the loss $\varphi$ and $H(\eta) = \inf_\alpha C_\eta(\alpha)$ the optimal
one.

Source: in substance, T. Zhang, *Statistical behavior and consistency of classification methods
based on convex risk minimization*, Annals of Statistics 32 (2004), 56–85, and P. L. Bartlett, M. I.
Jordan and J. D. McAuliffe, *Convexity, classification, and risk bounds*, Journal of the American
Statistical Association 101 (2006), 138–156; derived here: this statement. -/
theorem excessError_le_hinge {P η : X → ℝ} (hP : ∀ x, 0 ≤ P x)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (f : X → ℝ) :
    excessError P η f ≤ excessRisk (fun t => max 0 (1 - t)) P η f :=
  sum_le_excessRisk (fun t => le_max_left 0 (1 - t)) hP hη f (fun η => |2 * η - 1|)
    fun _ _ hη hα => abs_le_hinge hη hα

/-- **For every way of deciding at $f(x) = 0$ and nonnegative weights of total at most $1$, the
excess classification error of the sign of a score is at most the square root of its excess squared
risk.** For a finite set of inputs with weights $P(x) \ge 0$, probabilities $\eta(x) \in [0, 1]$ of
the label $1$ given $x$ and a real score $f$, with $\sum_x P(x) \le 1$, the excess classification
error of the sign of $f$, with every input where $f(x) = 0$ counted as decided wrongly, is at most
the square root of $\sum_x P(x) (C_{\eta(x)}(f(x)) - H(\eta(x)))$ for the squared loss
$\varphi(t) = (1 - t)^2$. Here, for $\eta \in [0, 1]$,
$C_\eta(\alpha) = \eta \varphi(\alpha) + (1 - \eta) \varphi(-\alpha)$ is the conditional risk of the
prediction $\alpha$ for the loss $\varphi$ and $H(\eta) = \inf_\alpha C_\eta(\alpha)$ the optimal
one.

Source: in substance, T. Zhang, *Statistical behavior and consistency of classification methods
based on convex risk minimization*, Annals of Statistics 32 (2004), 56–85, and P. L. Bartlett, M. I.
Jordan and J. D. McAuliffe, *Convexity, classification, and risk bounds*, Journal of the American
Statistical Association 101 (2006), 138–156; derived here: this statement. -/
theorem excessError_le_sqrt_square {P η : X → ℝ} (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x ≤ 1)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (f : X → ℝ) :
    excessError P η f ≤ √(excessRisk (fun t => (1 - t) ^ 2) P η f) := by
  rw [← Real.sqrt_sq (excessError_nonneg hP f)]
  exact Real.sqrt_le_sqrt ((sq_excessError_le hP hP1 f).trans
    (sum_le_excessRisk (fun t => sq_nonneg (1 - t)) hP hη f (fun η => (2 * η - 1) ^ 2)
      fun _ _ hη hα => sq_le_square hη hα))

/-- **For every way of deciding at $f(x) = 0$ and nonnegative weights of total at most $1$, the
excess classification error of the sign of a score is at most the square root of twice its excess
logistic risk.** For a finite set of inputs with weights $P(x) \ge 0$, probabilities
$\eta(x) \in [0, 1]$ of the label $1$ given $x$ and a real score $f$, with $\sum_x P(x) \le 1$, the
excess classification error of the sign of $f$, with every input where $f(x) = 0$ counted as decided
wrongly, is at most the square root of twice $\sum_x P(x) (C_{\eta(x)}(f(x)) - H(\eta(x)))$ for the
logistic loss $\varphi(t) = \log(1 + e^{-t})$. Here, for $\eta \in [0, 1]$,
$C_\eta(\alpha) = \eta \varphi(\alpha) + (1 - \eta) \varphi(-\alpha)$ is the conditional risk of the
prediction $\alpha$ for the loss $\varphi$ and $H(\eta) = \inf_\alpha C_\eta(\alpha)$ the optimal
one.

Source: in substance, T. Zhang, *Statistical behavior and consistency of classification methods
based on convex risk minimization*, Annals of Statistics 32 (2004), 56–85, and P. L. Bartlett, M. I.
Jordan and J. D. McAuliffe, *Convexity, classification, and risk bounds*, Journal of the American
Statistical Association 101 (2006), 138–156; derived here: this statement. -/
theorem excessError_le_sqrt_logistic {P η : X → ℝ} (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x ≤ 1)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (f : X → ℝ) :
    excessError P η f ≤ √(2 * excessRisk (logLoss true) P η f) := by
  have h0 : ∀ t, 0 ≤ logLoss true t := fun t => by
    rw [logLoss_true_eq]; exact neg_nonneg.2 (log_nonpos (sigmoid_nonneg t) (sigmoid_le_one t))
  have h := sum_le_excessRisk h0 hP hη f (fun η => (2 * η - 1) ^ 2 / 2)
    fun _ _ hη hα => sq_le_logistic hη hα
  have e : ∑ x, P x * ((2 * η x - 1) ^ 2 / 2) * (if f x * (2 * η x - 1) ≤ 0 then 1 else 0) =
      (∑ x, P x * (2 * η x - 1) ^ 2 * (if f x * (2 * η x - 1) ≤ 0 then 1 else 0)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [e] at h
  rw [← Real.sqrt_sq (excessError_nonneg hP f)]
  exact Real.sqrt_le_sqrt ((sq_excessError_le hP hP1 f).trans (by linarith))

end Cslib.MachineLearning.SurrogateExcessRisk
