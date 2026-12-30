/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.ProperScoring
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic

/-!
# Rewarding a calibrated confidence

A model gives an answer and a confidence $c \in [0, 1]$ that it is right. Its reward is $1$ for a
right answer, minus $w$ times the squared error of the confidence, $(1 - c)^2$ for a right answer
and $c^2$ for a wrong one. Does this reward keep a most likely answer best, so that asking for a
calibrated confidence costs no accuracy?

For $w \ge 0$ it does exactly when $w \le 1$. For $0 \le w \le 1$ the best pairs are the answers of
largest probability of being right, stated with that probability, any confidence being best for
$w = 0$. For $w > 1$, if some answer is surely wrong and every answer is right with probability
below $1 - 1/w$, the best pairs are the surely wrong answers stated with confidence $0$. With the
logarithmic score instead of the squared error, for every $w > 0$ an answer right with probability
in $(0, e^{-1/w})$ earns less than a surely wrong answer stated with a small enough confidence.

* `brierReward`, `logReward`: the mean rewards with the squared error and with the logarithmic score
  of the confidence.
* `isMaxOn_brierReward_iff`: for $0 \le w \le 1$, the best pairs are the most likely answers with
  their probability as confidence, or with any confidence for $w = 0$.
* `isMaxOn_brierReward_iff_of_one_lt`: for $w > 1$, when every answer is right with probability
  below $1 - 1/w$ and one is surely wrong, the best pairs are the surely wrong answers with
  confidence $0$.
* `brierReward_likeliest_iff`: for $w \ge 0$, every best pair gives a most likely answer, for all
  finite sets of answers and all their probabilities, exactly when $w \le 1$.
* `logReward_lt`: with the logarithmic score and $w > 0$, an answer right with probability in
  $(0, e^{-1/w})$, stated with any confidence in $(0, 1)$, earns less than a surely wrong answer
  stated with some confidence in $(0, 1)$.

## References

* G. W. Brier, *Verification of forecasts expressed in terms of probability*, Monthly Weather
  Review 78 (1950).
* M. Damani, I. Puri, S. Slocum, I. Shenfeld, L. Choshen, Y. Kim and J. Andreas, *Beyond Binary
  Rewards: Training LMs to Reason About Their Uncertainty*, arXiv preprint, 2025.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval

namespace Cslib.MachineLearning.VerifiableRewards.CalibrationReward

/-- **Mean reward of an answer with a stated confidence, for correctness and a squared-error penalty
of weight $w$.** A model gives an answer together with a confidence $c$; the answer is then checked,
and the model is paid $1$ if it is right, minus $w$ times the squared error of the confidence. For
real $w$, $p \in [0, 1]$ and $c$, this is the mean of $y - w(c - y)^2$ when $y$ is $1$ with
probability $p$ and $0$ otherwise: the mean reward of an answer that is right with probability $p$,
stated with the confidence $c$. It equals $p - w(p(1 - p) + (c - p)^2)$.

Source: in substance, for $w = 1$, the reward of M. Damani, I. Puri, S. Slocum, I. Shenfeld, L.
Choshen, Y. Kim and J. Andreas, *Beyond Binary Rewards: Training LMs to Reason About Their
Uncertainty*, arXiv preprint, 2025; the squared error of a confidence is the score of G. W. Brier,
*Verification of forecasts expressed in terms of probability*, Monthly Weather Review 78 (1950). -/
noncomputable def brierReward (w : ℝ) (p : I) (c : ℝ) : ℝ :=
  ∫ y, (y - w * (c - y) ^ 2) ∂(bernoulliMeasure (1 : ℝ) 0 p)

/-- **Mean reward of an answer with a stated confidence, for correctness and a logarithmic score of
weight $w$.** A model gives an answer together with a confidence $c$; the answer is then checked,
and the model is paid $1$ if it is right, plus $w$ times the logarithm of the probability that the
confidence gives to the checked outcome, $\log c$ if the answer is right and $\log(1 - c)$ if it is
wrong. For real $w$, $p \in [0, 1]$ and $c$, this is the mean of
$y + w(y\log c + (1 - y)\log(1 - c))$ when $y$ is $1$ with probability $p$ and $0$ otherwise; for
$0 < c < 1$ it is the mean reward of an answer that is right with probability $p$, stated with the
confidence $c$. It equals $p + w(p\log c + (1 - p)\log(1 - c))$, with $\log 0 = 0$ at $c = 0$ and
$c = 1$.

Source: introduced here. -/
noncomputable def logReward (w : ℝ) (p : I) (c : ℝ) : ℝ :=
  ∫ y, (y + w * (y * Real.log c + (1 - y) * Real.log (1 - c))) ∂(bernoulliMeasure (1 : ℝ) 0 p)

-- The best value of the reward with the Brier score over the confidences.
private def bestValue (w p : ℝ) : ℝ := (1 - w) * p + w * p ^ 2

private lemma brierReward_eq (w : ℝ) (p : I) (c : ℝ) :
    brierReward w p c = bestValue w p - w * (c - p) ^ 2 := by
  simp only [brierReward, integral_bernoulliMeasure, smul_eq_mul, bestValue]
  ring

private lemma logReward_eq (w : ℝ) (p : I) (c : ℝ) :
    logReward w p c = p + w * (p * Real.log c + (1 - p) * Real.log (1 - c)) := by
  simp only [logReward, integral_bernoulliMeasure, smul_eq_mul]
  ring

private lemma bestValue_lt {w x y : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hx : 0 ≤ x) (hxy : x < y) :
    bestValue w x < bestValue w y := by
  have hpos : 0 < (1 - w) + w * (x + y) := by
    rcases hw1.lt_or_eq with h | h
    · nlinarith [mul_nonneg hw0 (show 0 ≤ x + y by linarith)]
    · rw [h]
      linarith
  have he : bestValue w y - bestValue w x = (y - x) * ((1 - w) + w * (x + y)) := by
    simp only [bestValue]
    ring
  nlinarith [mul_pos (sub_pos.2 hxy) hpos]

/-- **For $0 \le w \le 1$, a pair of an answer and a confidence is best for the reward with a
squared-error penalty of weight $w$ exactly when the answer has the largest probability of being
right and, for $w > 0$, the confidence is that probability.** A model chooses an answer $y$ from a
set $Y$ together with a confidence $c$; the answer is then checked, and the model is paid $1$ if it
is right, minus $w$ times the squared error of the confidence, $(1 - c)^2$ if the answer is right
and $c^2$ if it is wrong. With $p(y) \in [0, 1]$ the probability that the answer $y$ is right, the
mean reward is $R(y, c) = p(y) - w(p(y)(1 - p(y)) + (c - p(y))^2)$. A pair $(y, c)$ is best when
$R(y, c) \ge R(y', c')$ for every answer $y'$ and every $c' \in [0, 1]$. For $0 \le w \le 1$, an
answer $y$ and a real $c$, the pair $(y, c)$ is best exactly when $p(y') \le p(y)$ for every answer
$y'$ and, if $w > 0$, $c = p(y)$.

For $w = 0$ the confidence is free. At $w = 1$ the best mean reward of an answer $y$ is
$R(y, p(y)) = p(y)^2$, so a surely wrong answer earns $0$.

Source: in substance, for $w = 1$: M. Damani, I. Puri, S. Slocum, I. Shenfeld, L. Choshen, Y. Kim
and J. Andreas, *Beyond Binary Rewards: Training LMs to Reason About Their Uncertainty*, arXiv
preprint, 2025. Derived here: the case $0 \le w < 1$, with its proof. -/
theorem isMaxOn_brierReward_iff {Y : Type*} {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (p : Y → I)
    (y : Y) (c : ℝ) :
    IsMaxOn (fun z : Y × ℝ => brierReward w (p z.1) z.2) (Set.univ ×ˢ Set.Icc 0 1) (y, c) ↔
      (∀ y', p y' ≤ p y) ∧ (0 < w → c = p y) := by
  simp only [isMaxOn_iff, Set.mem_prod, Set.mem_univ, true_and, Prod.forall, brierReward_eq]
  constructor
  · intro h
    have hmono : ∀ y', p y' ≤ p y := by
      intro y'
      by_contra hlt
      push Not at hlt
      have h1 := h y' (p y') (p y').2
      have h2 := bestValue_lt hw0 hw1 (p y).2.1 (show (p y : ℝ) < p y' from hlt)
      nlinarith [sq_nonneg (c - p y), mul_nonneg hw0 (sq_nonneg (c - p y))]
    refine ⟨hmono, fun hw => ?_⟩
    have h1 := h y (p y) (p y).2
    have : (c - p y) ^ 2 ≤ 0 := by nlinarith
    nlinarith [sq_nonneg (c - p y)]
  · rintro ⟨hmono, hc⟩ y' c' _
    have hle : bestValue w (p y') ≤ bestValue w (p y) := by
      rcases (hmono y').lt_or_eq with hlt | heq
      · exact (bestValue_lt hw0 hw1 (p y').2.1 hlt).le
      · rw [heq]
    rcases hw0.lt_or_eq with hw | hw
    · rw [hc hw]
      nlinarith [mul_nonneg hw0 (sq_nonneg (c' - p y'))]
    · subst hw
      simp only [zero_mul, sub_zero]
      exact hle

/-- **For $w > 1$, if some answer is surely wrong and every answer is right with probability below
$1 - 1/w$, the best pairs of an answer and a confidence for the reward with a squared-error penalty
of weight $w$ are the surely wrong answers stated with confidence $0$.** A model chooses an answer
$y$ from a set $Y$ together with a confidence $c$; the answer is then checked, and the model is paid
$1$ if it is right, minus $w$ times the squared error of the confidence, $(1 - c)^2$ if the answer
is right and $c^2$ if it is wrong. With $p(y) \in [0, 1]$ the probability that the answer $y$ is
right, the mean reward is $R(y, c) = p(y) - w(p(y)(1 - p(y)) + (c - p(y))^2)$. A pair $(y, c)$ is
best when $R(y, c) \ge R(y', c')$ for every answer $y'$ and every $c' \in [0, 1]$. For $w > 1$, if
$p(y_0) = 0$ for some answer $y_0$ and $p(y) < 1 - 1/w$ for every answer $y$, then for every answer
$y$ and real $c$ the pair $(y, c)$ is best exactly when $p(y) = 0$ and $c = 0$.

In words: when no answer is right with probability at least $1 - 1/w$ and some answer is surely
wrong, the best pair is a surely wrong answer with confidence $0$, and an answer that is right with
positive probability is never best.

Source: derived here, with its proof. -/
theorem isMaxOn_brierReward_iff_of_one_lt {Y : Type*} {w : ℝ} (hw : 1 < w) (p : Y → I)
    (h0 : ∃ y₀, (p y₀ : ℝ) = 0) (hp : ∀ y, (p y : ℝ) < 1 - 1 / w) (y : Y) (c : ℝ) :
    IsMaxOn (fun z : Y × ℝ => brierReward w (p z.1) z.2) (Set.univ ×ˢ Set.Icc 0 1) (y, c) ↔
      (p y : ℝ) = 0 ∧ c = 0 := by
  have hneg : ∀ y', bestValue w (p y') ≤ 0 ∧ (bestValue w (p y') = 0 → (p y' : ℝ) = 0) := by
    intro y'
    have hy := hp y'
    have hy0 := (p y').2.1
    have hw0 : 0 < w := by linarith
    have hb : (1 - w) + w * (p y' : ℝ) < 0 := by
      have : (p y' : ℝ) * w < (1 - 1 / w) * w := mul_lt_mul_of_pos_right hy hw0
      rw [sub_mul, one_div, inv_mul_cancel₀ hw0.ne'] at this
      linarith
    have he : bestValue w (p y') = (p y') * ((1 - w) + w * p y') := by simp only [bestValue]; ring
    refine ⟨by rw [he]; nlinarith, fun hz => ?_⟩
    rw [he] at hz
    rcases mul_eq_zero.1 hz with h | h
    · exact h
    · linarith
  simp only [isMaxOn_iff, Set.mem_prod, Set.mem_univ, true_and, Prod.forall, brierReward_eq]
  obtain ⟨y₀, hy₀⟩ := h0
  constructor
  · intro h
    have h1 := h y₀ 0 ⟨le_rfl, zero_le_one⟩
    rw [hy₀, show bestValue w 0 = 0 by simp [bestValue]] at h1
    have hw0 : 0 < w := by linarith
    have hn := (hneg y).1
    have hsq : 0 ≤ w * (c - p y) ^ 2 := mul_nonneg hw0.le (sq_nonneg _)
    have hz : bestValue w (p y) = 0 := by nlinarith
    have hpy := (hneg y).2 hz
    refine ⟨hpy, ?_⟩
    rw [hz, hpy] at h1
    have : (c - 0) ^ 2 ≤ 0 := by nlinarith
    nlinarith [sq_nonneg c]
  · rintro ⟨hpy, rfl⟩ y' c' _
    rw [hpy, show bestValue w 0 = 0 by simp [bestValue]]
    have hw0 : 0 < w := by linarith
    nlinarith [(hneg y').1, mul_nonneg hw0.le (sq_nonneg (c' - p y'))]

/-- **For $w \ge 0$, every best pair of an answer and a confidence for the reward with a
squared-error penalty of weight $w$ gives an answer of largest probability of being right, for every
finite set of answers and all their probabilities, exactly when $w \le 1$.** Let $w \ge 0$. A model
chooses one of $m$ answers $0, \dots, m - 1$ together with a confidence $c$; the answer is then
checked, and the model is paid $1$ if it is right, minus $w$ times the squared error of the
confidence. With $p(y) \in [0, 1]$ the probability that the answer $y$ is right, let
$R(y, c) = p(y) - w(p(y)(1 - p(y)) + (c - p(y))^2)$ be the mean reward, and call $(y, c)$ best when
$R(y, c) \ge R(y', c')$ for every answer $y'$ and every $c' \in [0, 1]$. Then the following are
equivalent:

1. for every $m$, every $p$ and every best pair $(y, c)$, $p(y') \le p(y)$ for every answer $y'$;
2. $w \le 1$.

Source: derived here, with its proof. -/
theorem brierReward_likeliest_iff {w : ℝ} (hw : 0 ≤ w) :
    (∀ (m : ℕ) (p : Fin m → I) (y : Fin m) (c : ℝ),
      IsMaxOn (fun z : Fin m × ℝ => brierReward w (p z.1) z.2) (Set.univ ×ˢ Set.Icc 0 1) (y, c) →
        ∀ y', p y' ≤ p y) ↔ w ≤ 1 := by
  constructor
  · intro h
    by_contra hw1
    push Not at hw1
    set ε : ℝ := (1 - 1 / w) / 2 with hε
    have hw0 : 0 < w := by linarith
    have hinv : 1 / w < 1 := by rw [div_lt_one hw0]; exact hw1
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hε1 : ε ≤ 1 := by
      have : 0 < 1 / w := by positivity
      rw [hε]; linarith
    let p : Fin 2 → I := ![⟨0, le_rfl, zero_le_one⟩, ⟨ε, hε0.le, hε1⟩]
    have hbest := (isMaxOn_brierReward_iff_of_one_lt hw1 p ⟨0, rfl⟩ (fun y => by
      fin_cases y
      · change (0 : ℝ) < 1 - 1 / w
        linarith
      · change ε < 1 - 1 / w
        rw [hε]; linarith) 0 0).2 ⟨rfl, rfl⟩
    have := h 2 p 0 0 hbest 1
    have h10 : ((p 1 : I) : ℝ) ≤ p 0 := this
    change ε ≤ 0 at h10
    linarith
  · intro hw1 m p y c hmax
    exact ((isMaxOn_brierReward_iff hw hw1 p y c).1 hmax).1

/-- **For $w > 0$, with a logarithmic score of weight $w$, an answer right with probability
$p \in (0, e^{-1/w})$, stated with any confidence in $(0, 1)$, earns less on average than a surely
wrong answer stated with some confidence in $(0, 1)$.** A model gives an answer together with a
confidence $c \in (0, 1)$; the answer is then checked, and the model is paid $1$ if it is right,
plus $w$ times $\log c$ if it is right and $w$ times $\log(1 - c)$ if it is wrong. With $p$ the
probability that the answer is right, the mean reward is
$L(p, c) = p + w(p\log c + (1 - p)\log(1 - c))$. For $w > 0$, $0 < p < e^{-1/w}$ and $c \in (0, 1)$
there is $c' \in (0, 1)$ with $L(p, c) < L(0, c')$.

The confidences $0$ and $1$ are excluded because the score is not finite there, so the convention
$\log 0 = 0$ plays no role. So for every $w > 0$ a surely wrong answer can earn more than an answer
that is right with positive probability.

Source: derived here, with its proof. -/
theorem logReward_lt {w : ℝ} (hw : 0 < w) {p : I} (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < Real.exp (-(1 / w))) {c : ℝ} (hc : c ∈ Set.Ioo 0 1) :
    ∃ c' ∈ Set.Ioo 0 1, logReward w p c < logReward w 0 c' := by
  have hgibbs : (p : ℝ) * Real.log c + (1 - p) * Real.log (1 - c) ≤
      (p : ℝ) * Real.log p + (1 - p) * Real.log (1 - p) := by
    by_cases hcp : c = p
    · rw [hcp]
    · have hs : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → MathlibExt.GameTheory.Regret.IsSimplex ![1 - x, x] := by
        intro x h0 h1
        rw [MathlibExt.GameTheory.Regret.isSimplex_iff]
        refine ⟨fun i => ?_, by simp [Fin.sum_univ_two]⟩
        fin_cases i <;> simp <;> linarith
      have h := MathlibExt.GameTheory.ProperScoring.logScore_lt_of_fullSupport (Fin 2)
        ![1 - (p : ℝ), p] ![1 - c, c] (hs p p.2.1 p.2.2) (hs c hc.1.le hc.2.le) (by
          intro he
          have := congrFun he 1
          simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
          exact hcp this) (by
          intro i
          fin_cases i <;> simp <;> linarith [hc.1, hc.2])
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
  have hl1 : (1 - (p : ℝ)) * Real.log (1 - p) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [p.2.2]) (Real.log_nonpos (by linarith [p.2.2])
      (by linarith))
  have hlog : Real.log p < -(1 / w) := by
    rw [Real.log_lt_iff_lt_exp hp0]
    exact hp
  have hr : logReward w p c < 0 := by
    rw [logReward_eq]
    have h1 : (p : ℝ) * (1 + w * Real.log p) < 0 := by
      have : 1 + w * Real.log p < 0 := by
        have := mul_lt_mul_of_pos_left hlog hw
        rw [mul_neg, mul_one_div_cancel hw.ne'] at this
        linarith
      exact mul_neg_of_pos_of_neg hp0 this
    nlinarith [mul_le_mul_of_nonneg_left hgibbs hw.le, mul_nonpos_of_nonneg_of_nonpos hw.le hl1]
  set r := logReward w p c with hrdef
  refine ⟨1 - Real.exp (r / (2 * w)), ⟨?_, ?_⟩, ?_⟩
  · have : Real.exp (r / (2 * w)) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos hr (by positivity)
    linarith
  · linarith [Real.exp_pos (r / (2 * w))]
  · rw [logReward_eq]
    simp only [Set.Icc.coe_zero, zero_mul, sub_zero, one_mul, zero_add, sub_sub_cancel,
      Real.log_exp]
    rw [mul_div_assoc', mul_comm 2 w, ← div_div, mul_div_cancel_left₀ _ hw.ne']
    linarith

end Cslib.MachineLearning.VerifiableRewards.CalibrationReward
