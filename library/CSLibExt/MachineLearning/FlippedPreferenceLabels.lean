/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Softplus

/-!
# What flipped preference labels do to a reward model

A reward model is fitted to pairwise preferences with the logistic (Bradley–Terry) loss: the label
"$y$ is preferred to $y'$" has probability $\sigma(r(y) - r(y'))$, with
$\sigma(x) = 1/(1 + e^{-x})$. Suppose that each label is flipped, independently of the pair, with
probability $\varepsilon$, where $0 \le \varepsilon < 1/2$, so that a pair with the true difference
of rewards $\theta$ has the observed label probability
$p = \varepsilon + (1 - 2\varepsilon)\sigma(\theta)$. What does the fit give, is the order of the
answers kept, and can the reward be recovered? All the losses are population losses.

* One pair at a time, for $0 \le \varepsilon < 1/2$, the logistic loss has the unique minimizer
  $g(\theta) = \log A(e^\theta)$, where
  $A(x) = (\varepsilon + (1 - \varepsilon) x)/((1 - \varepsilon) + \varepsilon x)$; this is the log
  odds of $p$. The function $g$ is odd and strictly increasing, so the order of two answers is
  kept. For $0 < \varepsilon < 1/2$, $|g(\theta)| < |\theta|$ for $\theta \ne 0$ and
  $|g(\theta)| < \log((1 - \varepsilon)/\varepsilon)$: the fitted differences are shrunk, and
  bounded whatever the true ones.
* For $0 \le \varepsilon < 1/2$ known, the logistic loss with
  $\varepsilon + (1 - 2\varepsilon)\sigma(d)$ in place of $\sigma(d)$ has the unique minimizer
  $d = \theta$.
* For $0 < \varepsilon < 1/2$, the fitted differences $g(r(y) - r(y'))$ of all pairs are the
  differences of one reward if and only if $r$ takes at most two values.

The clean preference probabilities of any reward are fitted exactly by that reward, but the noisy
ones by no reward as soon as three answers have different rewards.

## Main results

* `flipped_label_fit`: the fitted difference of one pair, its sign, its shrinkage and its bound.
* `corrected_loss_minimizer`: the corrected loss recovers the true difference.
* `no_reward_fits_flipped_labels`: a reward fits the fitted differences of all pairs if and only if
  the true reward takes at most two values.

## Implementation notes

The observed probability is `flippedProb`, the logistic loss `logisticLoss` (with `Real.softplus`),
the fitted difference `fittedDiff` and the corrected loss `correctedLoss`. Write $x = e^\theta$ and
$A(x) = (\varepsilon + (1 - \varepsilon) x)/((1 - \varepsilon) + \varepsilon x)$, so that
$g(\theta) = \log A(x)$.

* $p/(1 - p) = A(x)$, and the weighted logistic loss with the weights $p$ and $1 - p$ has its unique
  minimizer at the log odds (`Real.mul_softplus_neg_add_mul_softplus_lt_of_ne_log_div`).
* $A(1/x) = 1/A(x)$ gives the oddness; $A$ is increasing since
  $(1 - \varepsilon)^2 > \varepsilon^2$; $A(x) < x$ for $x > 1$ and $\varepsilon > 0$; and
  $\varepsilon/(1 - \varepsilon) < A(x) < (1 - \varepsilon)/\varepsilon$.
* With $u = g(d)$, $\log(1 + e^{-u}) = -\log q(d)$ and $\log(1 + e^{u}) = -\log(1 - q(d))$, so the
  corrected loss at $d$ is the logistic loss at $g(d)$, smallest when $g(d) = g(\theta)$, that is,
  $d = \theta$.
* For $s, t > 0$, $g(s + t) < g(s) + g(t)$: with $x = e^s$ and $y = e^t$, $A(x)A(y) - A(xy)$ has the
  sign of $\varepsilon(1 - \varepsilon)(1 - 2\varepsilon)(xy - 1)(x - 1)(y - 1) > 0$. Three rewards
  $a > b > c$ would need $g(a - c) = g(a - b) + g(b - c)$. Conversely, for two values $a$ and $b$,
  $r'(y) = g(r(y) - a)$ fits, since $g(0) = 0$ and $g$ is odd.

## References

* R. A. Bradley and M. E. Terry, *Rank Analysis of Incomplete Block Designs: I. The Method of Paired
  Comparisons*, Biometrika 39, 1952 (not read; unverified).
* G. Patrini, A. Rozza, A. K. Menon, R. Nock and L. Qu, *Making Deep Neural Networks Robust to Label
  Noise: a Loss Correction Approach*, CVPR 2017 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.FlippedPreferenceLabels

open Real

/-! ### Definitions -/

/-- **Probability of an observed preference label when a fraction of the labels is flipped.** For
real numbers $\varepsilon$ and $\theta$, let $\sigma(x) = 1/(1 + e^{-x})$. The observed probability
is $\varepsilon + (1 - 2\varepsilon)\sigma(\theta)$: for $0 \le \varepsilon \le 1$, the probability
of the label that prefers the first answer when the clean label has probability $\sigma(\theta)$ and
each label is flipped with probability $\varepsilon$.

Source: introduced here. -/
noncomputable def flippedProb (ε θ : ℝ) : ℝ :=
  ε + (1 - 2 * ε) * sigmoid θ

/-- **Population logistic loss of a fitted difference of rewards.** For real numbers $p$ and $d$,
$L_p(d) = p \log(1 + e^{-d}) + (1 - p) \log(1 + e^{d})$: for $0 \le p \le 1$, the expected logistic
loss of the fitted difference $d$ when the label that prefers the first answer has probability $p$.

Source: introduced here as notation. -/
noncomputable def logisticLoss (p d : ℝ) : ℝ :=
  p * softplus (-d) + (1 - p) * softplus d

/-- **Fitted difference of rewards under flipped preference labels.** For real numbers $\varepsilon$
and $\theta$, $$g(\theta) = \log \frac{\varepsilon + (1 - \varepsilon) e^\theta}{(1 - \varepsilon) +
\varepsilon e^\theta},$$ where the quotient is read as $0$ when its denominator is $0$, and where
$\log x$ means $\log |x|$ for $x \ne 0$ and $\log 0 = 0$. For $0 \le \varepsilon < 1/2$ the quotient
is positive.

Source: introduced here. -/
noncomputable def fittedDiff (ε θ : ℝ) : ℝ :=
  log ((ε + (1 - ε) * exp θ) / ((1 - ε) + ε * exp θ))

/-- **Corrected logistic loss for flipped preference labels.** For real numbers $\varepsilon$, $p$
and $d$, let $\sigma(x) = 1/(1 + e^{-x})$ and $q(d) = \varepsilon + (1 - 2\varepsilon)\sigma(d)$.
The corrected loss is $-p \log q(d) - (1 - p) \log(1 - q(d))$, where $\log x$ means $\log |x|$ for
$x \ne 0$ and $\log 0 = 0$.

Source: the forward loss correction of G. Patrini, A. Rozza, A. K. Menon, R. Nock and L. Qu, *Making
Deep Neural Networks Robust to Label Noise: a Loss Correction Approach*, CVPR 2017 (not read;
unverified); adapted: here for one pair of answers and labels flipped with probability
$\varepsilon$. -/
noncomputable def correctedLoss (ε p d : ℝ) : ℝ :=
  -(p * log (flippedProb ε d) + (1 - p) * log (1 - flippedProb ε d))

/-! ### The fitted difference -/

section Fit

variable {ε : ℝ}

-- The ratio `A(x) = (ε + (1 - ε) x) / ((1 - ε) + ε x)` in `g`.
private noncomputable def ratio (ε x : ℝ) : ℝ := (ε + (1 - ε) * x) / ((1 - ε) + ε * x)

private theorem num_pos (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) {x : ℝ} (hx : 0 < x) :
    0 < ε + (1 - ε) * x := by nlinarith

private theorem den_pos (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) {x : ℝ} (hx : 0 < x) :
    0 < (1 - ε) + ε * x := by nlinarith

private theorem ratio_pos (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) {x : ℝ} (hx : 0 < x) :
    0 < ratio ε x :=
  div_pos (num_pos hε0 hε1 hx) (den_pos hε0 hε1 hx)

-- The observed probability and its odds.
private theorem flippedProb_eq (θ : ℝ) :
    flippedProb ε θ = (ε + (1 - ε) * exp θ) / (1 + exp θ) := by
  have h1 : (0 : ℝ) < 1 + exp θ := by positivity
  have h2 : (0 : ℝ) < 1 + exp (-θ) := by positivity
  rw [flippedProb, sigmoid_def, exp_neg]
  have hx := exp_pos θ
  field_simp
  ring

private theorem one_sub_flippedProb_eq (θ : ℝ) :
    1 - flippedProb ε θ = ((1 - ε) + ε * exp θ) / (1 + exp θ) := by
  have h1 : (0 : ℝ) < 1 + exp θ := by positivity
  rw [flippedProb_eq]
  field_simp
  ring

private theorem flippedProb_pos (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (θ : ℝ) :
    0 < flippedProb ε θ := by
  rw [flippedProb_eq]
  exact div_pos (num_pos hε0 hε1 (exp_pos θ)) (by positivity)

private theorem one_sub_flippedProb_pos (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (θ : ℝ) :
    0 < 1 - flippedProb ε θ := by
  rw [one_sub_flippedProb_eq]
  exact div_pos (den_pos hε0 hε1 (exp_pos θ)) (by positivity)

private theorem fittedDiff_eq_log_odds (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (θ : ℝ) :
    fittedDiff ε θ = log (flippedProb ε θ / (1 - flippedProb ε θ)) := by
  rw [one_sub_flippedProb_eq, flippedProb_eq, fittedDiff]
  congr 1
  have h1 : (0 : ℝ) < 1 + exp θ := by positivity
  have h2 := den_pos hε0 hε1 (exp_pos θ)
  field_simp

private theorem ratio_lt_ratio (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) {x y : ℝ} (hx : 0 < x)
    (hxy : x < y) : ratio ε x < ratio ε y := by
  have hy : 0 < y := hx.trans hxy
  rw [ratio, ratio, div_lt_div_iff₀ (den_pos hε0 hε1 hx) (den_pos hε0 hε1 hy)]
  nlinarith

private theorem fittedDiff_strictMono (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    StrictMono (fittedDiff ε) := by
  intro θ θ' h
  exact log_lt_log (ratio_pos hε0 hε1 (exp_pos θ))
    (ratio_lt_ratio hε0 hε1 (exp_pos θ) (exp_lt_exp.mpr h))

private theorem fittedDiff_zero : fittedDiff ε 0 = 0 := by
  rw [fittedDiff, exp_zero, mul_one, mul_one, add_sub_cancel, sub_add_cancel, div_one, log_one]

private theorem fittedDiff_neg (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (θ : ℝ) :
    fittedDiff ε (-θ) = -fittedDiff ε θ := by
  have hx := exp_pos θ
  have h1 := num_pos hε0 hε1 hx
  have h2 := den_pos hε0 hε1 hx
  rw [fittedDiff, fittedDiff, ← log_inv, inv_div, exp_neg]
  congr 1
  have hinv := inv_pos.mpr hx
  have h3 : 0 < (1 - ε) + ε * (exp θ)⁻¹ := by nlinarith
  rw [div_eq_div_iff h3.ne' h1.ne']
  field_simp
  ring

private theorem fittedDiff_lt_self (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {θ : ℝ} (hθ : 0 < θ) :
    fittedDiff ε θ < θ := by
  have hx : 1 < exp θ := one_lt_exp_iff.mpr hθ
  have hx0 := exp_pos θ
  have h2 := den_pos hε0.le hε1 hx0
  have hlt : ratio ε (exp θ) < exp θ := by
    rw [ratio, div_lt_iff₀ h2]
    nlinarith [mul_pos hε0 (show 0 < exp θ * exp θ - 1 by nlinarith)]
  calc fittedDiff ε θ = log (ratio ε (exp θ)) := rfl
    _ < log (exp θ) := log_lt_log (ratio_pos hε0.le hε1 hx0) hlt
    _ = θ := log_exp θ

private theorem abs_fittedDiff_lt (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (θ : ℝ) :
    |fittedDiff ε θ| < log ((1 - ε) / ε) := by
  have hx0 := exp_pos θ
  have h1 := num_pos hε0.le hε1 hx0
  have h2 := den_pos hε0.le hε1 hx0
  have hb : 0 < 1 - ε := by linarith
  have hup : ratio ε (exp θ) < (1 - ε) / ε := by
    rw [ratio, div_lt_div_iff₀ h2 hε0]
    nlinarith
  have hlow : ε / (1 - ε) < ratio ε (exp θ) := by
    rw [ratio, div_lt_div_iff₀ hb h2]
    nlinarith
  have hpos := ratio_pos hε0.le hε1 hx0
  rw [abs_lt]
  constructor
  · rw [← log_inv, inv_div]
    exact log_lt_log (div_pos hε0 hb) hlow
  · exact log_lt_log hpos hup

-- The loss of item 1 has its unique minimum at the log odds of the label.
private theorem logisticLoss_lt (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (θ d : ℝ)
    (hd : d ≠ fittedDiff ε θ) :
    logisticLoss (flippedProb ε θ) (fittedDiff ε θ) < logisticLoss (flippedProb ε θ) d := by
  have ha := flippedProb_pos hε0 hε1 θ
  have hb := one_sub_flippedProb_pos hε0 hε1 θ
  rw [fittedDiff_eq_log_odds hε0 hε1] at hd ⊢
  exact mul_softplus_neg_add_mul_softplus_lt_of_ne_log_div ha hb hd

-- The corrected loss at `d` is the loss of item 1 at `g(d)`.
private theorem correctedLoss_eq (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (p d : ℝ) :
    correctedLoss ε p d = logisticLoss p (fittedDiff ε d) := by
  have hq := flippedProb_pos hε0 hε1 d
  have hq' := one_sub_flippedProb_pos hε0 hε1 d
  set q := flippedProb ε d
  have hodds : 0 < q / (1 - q) := div_pos hq hq'
  have e1 : softplus (-log (q / (1 - q))) = -log q := by
    rw [softplus, exp_neg, exp_log hodds, inv_div,
      show 1 + (1 - q) / q = 1 / q by field_simp; ring, one_div, log_inv]
  have e2 : softplus (log (q / (1 - q))) = -log (1 - q) := by
    rw [softplus, exp_log hodds, show 1 + q / (1 - q) = 1 / (1 - q) by field_simp; ring, one_div,
      log_inv]
  rw [logisticLoss, fittedDiff_eq_log_odds hε0 hε1, e1, e2, correctedLoss]
  ring

-- `g` is strictly subadditive on the positive numbers.
private theorem fittedDiff_add_lt (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) : fittedDiff ε (s + t) < fittedDiff ε s + fittedDiff ε t := by
  have hx : 1 < exp s := one_lt_exp_iff.mpr hs
  have hy : 1 < exp t := one_lt_exp_iff.mpr ht
  set x := exp s
  set y := exp t
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxy0 : 0 < x * y := mul_pos hx0 hy0
  have key : ratio ε (x * y) < ratio ε x * ratio ε y := by
    rw [ratio, ratio, ratio, div_mul_div_comm,
      div_lt_div_iff₀ (den_pos hε0.le hε1 hxy0)
        (mul_pos (den_pos hε0.le hε1 hx0) (den_pos hε0.le hε1 hy0))]
    have e : (ε + (1 - ε) * x) * (ε + (1 - ε) * y) * ((1 - ε) + ε * (x * y)) -
        (ε + (1 - ε) * (x * y)) * (((1 - ε) + ε * x) * ((1 - ε) + ε * y)) =
          ε * (1 - ε) * (1 - 2 * ε) * (x * y - 1) * ((x - 1) * (y - 1)) := by ring
    have hpos : 0 < ε * (1 - ε) * (1 - 2 * ε) * (x * y - 1) * ((x - 1) * (y - 1)) := by
      have h1 : 0 < x * y - 1 := by nlinarith
      have h2 : 0 < (x - 1) * (y - 1) := mul_pos (by linarith) (by linarith)
      have h3 : 0 < ε * (1 - ε) * (1 - 2 * ε) :=
        mul_pos (mul_pos hε0 (by linarith)) (by linarith)
      positivity
    linarith
  have hrx := ratio_pos hε0.le hε1 hx0
  have hry := ratio_pos hε0.le hε1 hy0
  calc fittedDiff ε (s + t) = log (ratio ε (x * y)) := by
        rw [fittedDiff, exp_add]
        rfl
    _ < log (ratio ε x * ratio ε y) := log_lt_log (ratio_pos hε0.le hε1 hxy0) key
    _ = fittedDiff ε s + fittedDiff ε t := by
        rw [log_mul hrx.ne' hry.ne']
        rfl

end Fit

/-! ### The theorems -/

/-- **When a fraction $\varepsilon < 1/2$ of the preference labels is flipped, the logistic fit of
a difference of rewards keeps its sign and, if $\varepsilon > 0$, shrinks it.** Let
$\sigma(x) = 1/(1 + e^{-x})$. Two answers $y$ and $y'$ have true rewards with difference
$\theta = r(y) - r(y')$, and the clean label "$y$ is preferred to $y'$" has probability
$\sigma(\theta)$. Each label is flipped, independently of the pair, with probability $\varepsilon$,
so the observed label has probability $p = \varepsilon + (1 - 2\varepsilon) \sigma(\theta)$. Let
$0 \le \varepsilon < 1/2$. The population logistic loss of a fitted difference $d$ for this pair is
$L(d) = p \log(1 + e^{-d}) + (1 - p) \log(1 + e^{d})$. For $x > 0$ let
$A(x) = (\varepsilon + (1 - \varepsilon) x)/((1 - \varepsilon) + \varepsilon x)$, and let
$g(\theta) = \log A(e^\theta)$. Then:

1. $g(\theta) = \log(p / (1 - p))$, and $L(g(\theta)) < L(d)$ for every $d \ne g(\theta)$: the
   fitted difference is $g(\theta)$;
2. $g(-\theta) = -g(\theta)$, $g$ is strictly increasing, and $g(\theta) > 0$ for $\theta > 0$;
3. if $\varepsilon > 0$, then $g(\theta) < \theta$ for $\theta > 0$, and
   $|g(\theta)| < \log((1 - \varepsilon)/\varepsilon)$ for every $\theta$.

So, for $\varepsilon > 0$, the fitted difference of two answers with different rewards has the right
sign, is strictly smaller in absolute value than the true one (for $\theta < 0$ by the oddness of
$g$), and never exceeds $\log((1 - \varepsilon)/\varepsilon)$ in absolute value.

Source: derived here. The model in which the label preferring $y$ to $y'$ has probability
$\sigma(r(y) - r(y'))$ is that of R. A. Bradley and M. E. Terry, *Rank Analysis of Incomplete Block
Designs: I. The Method of Paired Comparisons*, Biometrika 39, 1952 (not read; unverified). -/
theorem flipped_label_fit {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    (∀ θ, fittedDiff ε θ = log (flippedProb ε θ / (1 - flippedProb ε θ)) ∧
      ∀ d, d ≠ fittedDiff ε θ →
        logisticLoss (flippedProb ε θ) (fittedDiff ε θ) < logisticLoss (flippedProb ε θ) d) ∧
    (∀ θ, fittedDiff ε (-θ) = -fittedDiff ε θ) ∧ StrictMono (fittedDiff ε) ∧
    (∀ θ, 0 < θ → 0 < fittedDiff ε θ) ∧
    (0 < ε → ∀ θ, 0 < θ → fittedDiff ε θ < θ) ∧
    (0 < ε → ∀ θ, |fittedDiff ε θ| < log ((1 - ε) / ε)) := by
  refine ⟨fun θ => ⟨fittedDiff_eq_log_odds hε0 hε1 θ, fun d hd => logisticLoss_lt hε0 hε1 θ d hd⟩,
    fittedDiff_neg hε0 hε1, fittedDiff_strictMono hε0 hε1, fun θ hθ => ?_,
    fun h θ hθ => fittedDiff_lt_self h hε1 hθ, fun h θ => abs_fittedDiff_lt h hε1 θ⟩
  have := fittedDiff_strictMono hε0 hε1 hθ
  rwa [fittedDiff_zero] at this

/-- **When the fraction of flipped preference labels is known, the corrected logistic loss is
smallest at the true difference of rewards.** Let $\sigma(x) = 1/(1 + e^{-x})$. Two answers $y$ and
$y'$ have true rewards with difference $\theta = r(y) - r(y')$, and the clean label "$y$ is
preferred to $y'$" has probability $\sigma(\theta)$. Each label is flipped, independently of the
pair, with probability $\varepsilon$, so the observed label has probability
$p = \varepsilon + (1 - 2\varepsilon) \sigma(\theta)$. Let $0 \le \varepsilon < 1/2$. For a fitted
difference $d$, let $q(d) = \varepsilon + (1 - 2\varepsilon) \sigma(d)$, and let the corrected loss
be the population logistic loss with $q(d)$ in place of $\sigma(d)$:
$$C(d) = -p \log q(d) - (1 - p) \log(1 - q(d)).$$
Then $C(\theta) < C(d)$ for every $d \ne \theta$: the corrected loss has the unique minimizer
$d = \theta$.

Source: that the population minimizer of the loss corrected by composing the label probability of
the model with the known flipping probabilities is the clean parameter is shown, for the forward
loss correction, by G. Patrini, A. Rozza, A. K. Menon, R. Nock and L. Qu, *Making Deep Neural
Networks Robust to Label Noise: a Loss Correction Approach*, CVPR 2017 (not read; unverified); here
for one pair of answers, with a unique minimizer. The model in which the label preferring $y$ to
$y'$ has probability $\sigma(r(y) - r(y'))$ is that of R. A. Bradley and M. E. Terry, *Rank Analysis
of Incomplete Block Designs: I. The Method of Paired Comparisons*, Biometrika 39, 1952 (not read;
unverified). Derived here: this form, with its proof. -/
theorem corrected_loss_minimizer {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (θ d : ℝ)
    (hd : d ≠ θ) :
    correctedLoss ε (flippedProb ε θ) θ < correctedLoss ε (flippedProb ε θ) d := by
  rw [correctedLoss_eq hε0 hε1, correctedLoss_eq hε0 hε1]
  exact logisticLoss_lt hε0 hε1 θ _ ((fittedDiff_strictMono hε0 hε1).injective.ne hd)

/-- **When each preference label is flipped with probability $0 < \varepsilon < 1/2$, the fitted
differences of all pairs are the differences of one reward only when the true reward takes at most
two values.** Let $0 < \varepsilon < 1/2$ be the probability with which each label is flipped,
independently of the pair. For $x > 0$ let $A(x) = (\varepsilon + (1 - \varepsilon) x)/((1 -
\varepsilon) + \varepsilon x)$, and let $g(\theta) = \log A(e^\theta)$. Let $r$ be a reward on a set
$Y$ of answers, and call $g(r(y) - r(y'))$ the fitted difference of the pair $y, y'$. There is a
reward $r'$ on $Y$ with $r'(y) - r'(y') = g(r(y) - r(y'))$ for all $y, y' \in Y$ if and only if $r$
takes at most two values.

Source: derived here. The model in which the label preferring $y$ to $y'$ has probability
$\sigma(r(y) - r(y'))$ is that of R. A. Bradley and M. E. Terry, *Rank Analysis of Incomplete Block
Designs: I. The Method of Paired Comparisons*, Biometrika 39, 1952 (not read; unverified). -/
theorem no_reward_fits_flipped_labels {Y : Type*} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (r : Y → ℝ) :
    (∃ r' : Y → ℝ, ∀ y y', r' y - r' y' = fittedDiff ε (r y - r y')) ↔
      ∃ a b : ℝ, ∀ y, r y = a ∨ r y = b := by
  constructor
  · rintro ⟨r', hr'⟩
    -- three increasing values are impossible
    have key : ∀ y₁ y₂ y₃, r y₃ < r y₂ → r y₂ < r y₁ → False := by
      intro y₁ y₂ y₃ h32 h21
      have h := fittedDiff_add_lt hε0 hε1 (sub_pos.mpr h21) (sub_pos.mpr h32)
      have e : r y₁ - r y₂ + (r y₂ - r y₃) = r y₁ - r y₃ := by ring
      rw [e, ← hr', ← hr', ← hr'] at h
      linarith
    by_contra hne
    obtain ⟨y₁⟩ : Nonempty Y := by
      by_contra h0
      exact hne ⟨0, 0, fun y => absurd ⟨y⟩ h0⟩
    obtain ⟨y₂, h₂⟩ : ∃ y₂, r y₂ ≠ r y₁ := by
      by_contra h0
      exact hne ⟨r y₁, r y₁, fun y => Or.inl (not_not.mp fun h => h0 ⟨y, h⟩)⟩
    obtain ⟨y₃, h₃, h₃'⟩ : ∃ y₃, r y₃ ≠ r y₁ ∧ r y₃ ≠ r y₂ := by
      by_contra h0
      refine hne ⟨r y₁, r y₂, fun y => ?_⟩
      by_cases h : r y = r y₁
      · exact Or.inl h
      · exact Or.inr (not_not.mp fun h' => h0 ⟨y, h, h'⟩)
    rcases lt_or_gt_of_ne h₂ with h | h <;> rcases lt_or_gt_of_ne h₃ with h' | h' <;>
      rcases lt_or_gt_of_ne h₃' with h'' | h'' <;>
      first
      | exact key y₁ y₂ y₃ ‹_› ‹_› | exact key y₁ y₃ y₂ ‹_› ‹_› | exact key y₂ y₁ y₃ ‹_› ‹_›
      | exact key y₂ y₃ y₁ ‹_› ‹_› | exact key y₃ y₁ y₂ ‹_› ‹_› | exact key y₃ y₂ y₁ ‹_› ‹_›
  · rintro ⟨a, b, hab⟩
    refine ⟨fun y => fittedDiff ε (r y - a), fun y y' => ?_⟩
    have hneg := fittedDiff_neg hε0.le hε1
    have h0 : fittedDiff ε 0 = 0 := fittedDiff_zero
    change fittedDiff ε (r y - a) - fittedDiff ε (r y' - a) = fittedDiff ε (r y - r y')
    rcases hab y with hy | hy <;> rcases hab y' with hy' | hy' <;> rw [hy, hy']
    · simp only [sub_self, h0]
    · rw [sub_self, h0, zero_sub, ← hneg, neg_sub]
    · rw [sub_self, h0, sub_zero]
    · simp only [sub_self, h0]

end Cslib.MachineLearning.FlippedPreferenceLabels
