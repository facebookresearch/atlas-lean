/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import MathlibExt.Analysis.SpecialFunctions.SigmoidLogOdds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import MathlibExt.Analysis.SpecialFunctions.SigmoidRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averages of a logistic function at shifted points

If the order of two answers affects a comparison, one can ask in both orders and average. What does
the average measure, and is it the right thing to average? In a simple model, with $\sigma(z) =
1/(1 + e^{-z})$, an answer whose reward exceeds that of the other one by $\Delta$, which may be
negative, wins with probability $\sigma(\Delta + b)$ when it is read first and $\sigma(\Delta - b)$
when it is read second, where $b$ is a bias for the first position on the log-odds scale. The
statements are about real numbers $\Delta$ and $b$.

* With one order, the worse answer can be preferred more than half of the time exactly when the
  difference $\Delta > 0$ is smaller than the size of the bias, $\Delta < |b|$.
* The average of the two probabilities is $1/2 + \sinh\Delta / (2(\cosh\Delta + \cosh b))$: it is on
  the right side of $1/2$ for every bias, but for $b \ne 0$ and $\Delta \ne 0$ it is strictly closer
  to $1/2$ than $\sigma(\Delta)$, and it tends to $1/2$ as $|b| \to \infty$.
* The mean of the two log-odds, $\log(p / (1 - p))$, is exactly $\Delta$, and half their difference
  is $b$; every pair of probabilities in $(0, 1)$ comes from exactly one pair $(\Delta, b)$.
* The log-odds of the averaged probability lie strictly between $0$ and $\Delta$ when $\Delta > 0$
  and $b \ne 0$, and they need not be differences of scores: with the scores $\log 4, \log 2, 0$ and
  the bias $\log 3$ they are $\log(22/13)$, $\log(22/13)$ and $\log(68/23)$.

In this model the mean of the two log-odds recovers the reward difference for the pair. The log-odds
of the mean probability have the same sign, but strictly smaller magnitude when both the bias and
the difference are nonzero. The model assumes one bias for all pairs, additive on the log-odds
scale, and known probabilities; nothing is said on their estimation from samples.

## Main results

* `half_lt_sigmoid_shift_iff`: one order.
* `average_sigmoid_shift`: the average of the two probabilities.
* `logOdds_sigmoid_shift`: the mean of the two log-odds.
* `averagedLogOdds_shrinks`: the log-odds of the average.
* `averagedLogOdds_not_differences`: an example where they are not differences of scores.

## Implementation notes

`logOdds p` is $\log(p / (1 - p))$, with Mathlib's conventions for the logarithm and the division
outside $(0, 1)$, and `averagedLogOdds Δ b` is the log-odds of the average of the two values of
`Real.sigmoid`. The log-odds of the logistic function uses `Real.sigmoid_div_sigmoid_neg` of
`MathlibExt.Analysis.SpecialFunctions.SigmoidRatio`, and the values at logarithms use
`Real.sigmoid_log_sub_log` of `MathlibExt.Analysis.SpecialFunctions.SigmoidLogOdds`.

## References

* L. Zheng and others, *Judging LLM-as-a-Judge with MT-Bench and Chatbot Arena*, Conference on
  Neural Information Processing Systems (NeurIPS) 2023, Sections 3.3 and 3.4 (not read; unverified)
* B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in evolutionary games*,
  PLoS Comput. Biol. 9 (2013) e1003381, Results, Games with two strategies (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Analysis.SpecialFunctions.SigmoidShiftAverage

open Real Filter Topology

/-! ### One order -/

-- The logistic function is above one half exactly at positive numbers.
private theorem half_lt_sigmoid_iff (x : ℝ) : 1 / 2 < sigmoid x ↔ 0 < x := by
  rw [show (1 / 2 : ℝ) = sigmoid 0 by rw [sigmoid_zero]; norm_num, sigmoid_lt_iff]

/-- **For a difference $\Delta$ and a shift $b$, $\sigma(b - \Delta) > 1/2$ exactly when
$\Delta < b$, $\sigma(-b - \Delta) > 1/2$ exactly when $\Delta < -b$, and one of the two exceeds
$1/2$ exactly when $\Delta < |b|$.** Let $\sigma(z) = 1 / (1 + e^{-z})$ be the logistic function.
For all real numbers $\Delta$ and $b$:

1. $\sigma(b - \Delta) > 1/2$ if and only if $\Delta < b$;
2. $\sigma(-b - \Delta) > 1/2$ if and only if $\Delta < -b$;
3. the larger of $\sigma(b - \Delta)$ and $\sigma(-b - \Delta)$ exceeds $1/2$ if and only if
   $\Delta < |b|$.

Suppose that the reward of an answer exceeds that of another one by $\Delta > 0$ and that a judge
favours the answer it reads first by $b$ on the log-odds scale: the worse answer wins with
probability $\sigma(b - \Delta)$ when it is read first and $\sigma(-b - \Delta)$ when it is read
second. With one order the judge can prefer the worse answer more than half of the time exactly
when $\Delta < |b|$.

Source: derived here. That language models used as judges prefer the answer in one position, most of
them the first, is documented in L. Zheng and others, *Judging LLM-as-a-Judge with MT-Bench and
Chatbot Arena*, Conference on Neural Information Processing Systems (NeurIPS) 2023, Section 3.3 (not
read; unverified); its Section 3.4 describes two remedies, declaring a win only when an answer is
preferred in both orders, and assigning the positions at random. -/
theorem half_lt_sigmoid_shift_iff (Δ b : ℝ) :
    (1 / 2 < sigmoid (b - Δ) ↔ Δ < b) ∧ (1 / 2 < sigmoid (-b - Δ) ↔ Δ < -b) ∧
    (1 / 2 < max (sigmoid (b - Δ)) (sigmoid (-b - Δ)) ↔ Δ < |b|) := by
  have h1 : 1 / 2 < sigmoid (b - Δ) ↔ Δ < b := by
    rw [half_lt_sigmoid_iff]; constructor <;> intro <;> linarith
  have h2 : 1 / 2 < sigmoid (-b - Δ) ↔ Δ < -b := by
    rw [half_lt_sigmoid_iff]; constructor <;> intro <;> linarith
  refine ⟨h1, h2, ?_⟩
  rw [lt_max_iff, h1, h2, lt_abs]

/-! ### Averaging the probabilities -/

/-- **The average $(\sigma(\Delta + b) + \sigma(\Delta - b))/2$ is
$1/2 + \sinh\Delta/(2(\cosh\Delta + \cosh b))$: on the same side of $1/2$ as $\sigma(\Delta)$,
strictly closer to $1/2$ when $\Delta \ne 0$ and $b \ne 0$, and tending to $1/2$ as
$|b| \to \infty$.** Let $\sigma(z) = 1 / (1 + e^{-z})$ be the logistic function. Let
$m = (\sigma(\Delta + b) + \sigma(\Delta - b))/2$, for real numbers $\Delta$ and $b$. Then:

1. $m = 1/2 + \sinh\Delta / (2(\cosh\Delta + \cosh b))$;
2. $m > 1/2$ if and only if $\Delta > 0$;
3. $m < 1/2$ if and only if $\Delta < 0$;
4. if $b \ne 0$ and $\Delta \ne 0$, then $|m - 1/2| < |\sigma(\Delta) - 1/2|$;
5. for a fixed $\Delta$, $m$ tends to $1/2$ as $b \to +\infty$ and as $b \to -\infty$.

Suppose that the reward of an answer exceeds that of another one by $\Delta$, which may be
negative, and that a judge favours the answer it reads first by $b$ on the log-odds scale: the
first answer wins with probability $\sigma(\Delta + b)$ when it is read first and
$\sigma(\Delta - b)$ when it is read second. The average of the two probabilities is on the right
side of $1/2$ for every bias, but for $b \ne 0$ and $\Delta \ne 0$ it is closer to $1/2$ than the
probability $\sigma(\Delta)$ without bias.

Source: derived here. -/
theorem average_sigmoid_shift (Δ b : ℝ) :
    (sigmoid (Δ + b) + sigmoid (Δ - b)) / 2 = 1 / 2 + sinh Δ / (2 * (cosh Δ + cosh b)) ∧
    (1 / 2 < (sigmoid (Δ + b) + sigmoid (Δ - b)) / 2 ↔ 0 < Δ) ∧
    ((sigmoid (Δ + b) + sigmoid (Δ - b)) / 2 < 1 / 2 ↔ Δ < 0) ∧
    (b ≠ 0 → Δ ≠ 0 →
      |(sigmoid (Δ + b) + sigmoid (Δ - b)) / 2 - 1 / 2| < |sigmoid Δ - 1 / 2|) ∧
    Tendsto (fun b => (sigmoid (Δ + b) + sigmoid (Δ - b)) / 2) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun b => (sigmoid (Δ + b) + sigmoid (Δ - b)) / 2) atBot (𝓝 (1 / 2)) := by
  -- the identity, for every shift
  have hid : ∀ c : ℝ, (sigmoid (Δ + c) + sigmoid (Δ - c)) / 2 =
      1 / 2 + sinh Δ / (2 * (cosh Δ + cosh c)) := by
    intro c
    have hD := exp_pos Δ
    have hC := exp_pos c
    rw [sigmoid_def, sigmoid_def, sinh_eq, cosh_eq, cosh_eq, neg_add, exp_add, neg_sub, exp_sub,
      exp_neg, exp_neg]
    have h1 : 0 < 1 + (rexp Δ)⁻¹ * (rexp c)⁻¹ := by positivity
    have h2 : 0 < 1 + rexp c / rexp Δ := by positivity
    have h3 : 0 < 2 * ((rexp Δ + (rexp Δ)⁻¹) / 2 + (rexp c + (rexp c)⁻¹) / 2) := by positivity
    field_simp
    ring
  have hden : ∀ c : ℝ, 0 < 2 * (cosh Δ + cosh c) := fun c => by
    have := cosh_pos Δ
    have := cosh_pos c
    linarith
  have hsign : ∀ c : ℝ, (0 < sinh Δ / (2 * (cosh Δ + cosh c)) ↔ 0 < Δ) ∧
      (sinh Δ / (2 * (cosh Δ + cosh c)) < 0 ↔ Δ < 0) := fun c =>
    ⟨by rw [div_pos_iff_of_pos_right (hden c), sinh_pos_iff],
      by rw [div_neg_iff, sinh_neg_iff]
         constructor
         · rintro (⟨_, h⟩ | ⟨h, _⟩)
           · exact absurd (hden c) (not_lt.mpr h.le)
           · exact h
         · intro h
           exact Or.inr ⟨h, hden c⟩⟩
  refine ⟨hid b, ?_, ?_, fun hb hΔ => ?_, ?_, ?_⟩
  · rw [hid b]
    constructor
    · intro h
      exact (hsign b).1.mp (by linarith)
    · intro h
      have := (hsign b).1.mpr h
      linarith
  · rw [hid b]
    constructor
    · intro h
      exact (hsign b).2.mp (by linarith)
    · intro h
      have := (hsign b).2.mpr h
      linarith
  · -- at shift `0` the average is the logistic function itself
    have h0 := hid 0
    rw [add_zero, sub_zero, add_self_div_two, cosh_zero] at h0
    have hpos1 : (0 : ℝ) < 2 * (cosh Δ + 1) := by have := cosh_pos Δ; linarith
    rw [hid b, h0, add_sub_cancel_left, add_sub_cancel_left, abs_div, abs_div,
      abs_of_pos (hden b), abs_of_pos hpos1]
    have hs : 0 < |sinh Δ| := abs_pos.mpr (sinh_ne_zero.mpr hΔ)
    have hc : 1 < cosh b := one_lt_cosh.mpr hb
    exact div_lt_div_of_pos_left hs (by have := cosh_pos Δ; linarith) (by linarith)
  · have h1 : Tendsto (fun b => sigmoid (Δ + b)) atTop (𝓝 1) :=
      tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_left _ Δ tendsto_id)
    have h2 : Tendsto (fun b => sigmoid (Δ - b)) atTop (𝓝 0) :=
      tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_left _ Δ tendsto_neg_atTop_atBot)
    have := (h1.add h2).div_const 2
    simpa using this
  · have h1 : Tendsto (fun b => sigmoid (Δ + b)) atBot (𝓝 0) :=
      tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_left _ Δ tendsto_id)
    have h2 : Tendsto (fun b => sigmoid (Δ - b)) atBot (𝓝 1) :=
      tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_left _ Δ tendsto_neg_atBot_atTop)
    have := (h1.add h2).div_const 2
    simpa using this

/-! ### Averaging the log-odds -/

/-- **Log-odds of a number.** For a real number $p$, the log-odds is $\log(p / (1 - p))$, with $\log
0 = 0$, $\log x = \log |x|$ for $x < 0$, and $p / 0 = 0$; for $p \in (0, 1)$ it is the usual
log-odds of a probability. It is another name for `Real.logOdds`.

Source: introduced here as notation. -/
noncomputable abbrev logOdds (p : ℝ) : ℝ := Real.logOdds p

-- The logistic function of the log-odds of a probability in `(0, 1)` is that probability.
private theorem sigmoid_logOdds {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : sigmoid (logOdds p) = p := by
  rw [logOdds, Real.logOdds, log_div h0.ne' (by linarith), sigmoid_log_sub_log h0 (by linarith)]
  ring_nf

/-- **The mean of the log-odds of $\sigma(\Delta + b)$ and $\sigma(\Delta - b)$ is $\Delta$, half
their difference is $b$, and every pair of probabilities in $(0, 1)$ comes from exactly one pair
$(\Delta, b)$.** Let $\sigma(z) = 1 / (1 + e^{-z})$ be the logistic function. The log-odds of a real
number $p$ is $\log(p / (1 - p))$. Then:

1. the log-odds of $\sigma(x)$ is $x$, for every real $x$;
2. for all real $\Delta$ and $b$, the mean of the log-odds of $\sigma(\Delta + b)$ and
   $\sigma(\Delta - b)$ is $\Delta$, and half their difference, in that order, is $b$;
3. for all $p, q$ in $(0, 1)$ there is exactly one pair $(\Delta, b)$ of real numbers with
   $\sigma(\Delta + b) = p$ and $\sigma(\Delta - b) = q$.

Suppose that the reward of an answer exceeds that of another one by $\Delta$, which may be
negative, and that a judge favours the answer it reads first by $b$ on the log-odds scale: the
first answer wins with probability $\sigma(\Delta + b)$ when it is read first and
$\sigma(\Delta - b)$ when it is read second. The mean of the two log-odds is the difference of
rewards, for every bias, and the two probabilities determine both the difference and the bias.

Source: item 1 is the logarithm of the identity $\sigma(x)/\sigma(-x) = e^x$ of B. Wu, J. García, C.
Hauert and A. Traulsen, *Extrapolating weak selection in evolutionary games*, PLoS Comput. Biol. 9
(2013) e1003381, Results, Games with two strategies (not read; unverified). Derived here: items 2
and 3, with their proofs. -/
theorem logOdds_sigmoid_shift :
    (∀ x, logOdds (sigmoid x) = x) ∧
    (∀ Δ b, (logOdds (sigmoid (Δ + b)) + logOdds (sigmoid (Δ - b))) / 2 = Δ ∧
      (logOdds (sigmoid (Δ + b)) - logOdds (sigmoid (Δ - b))) / 2 = b) ∧
    ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
      ∃! z : ℝ × ℝ, sigmoid (z.1 + z.2) = p ∧ sigmoid (z.1 - z.2) = q := by
  have hlog : ∀ x, logOdds (sigmoid x) = x := by
    intro x
    rw [logOdds, Real.logOdds, ← sigmoid_neg, sigmoid_div_sigmoid_neg, log_exp]
  refine ⟨hlog, fun Δ b => ⟨by rw [hlog, hlog]; ring, by rw [hlog, hlog]; ring⟩,
    fun p q hp0 hp1 hq0 hq1 => ?_⟩
  refine ⟨((logOdds p + logOdds q) / 2, (logOdds p - logOdds q) / 2), ⟨?_, ?_⟩, ?_⟩
  · rw [show (logOdds p + logOdds q) / 2 + (logOdds p - logOdds q) / 2 = logOdds p by ring,
      sigmoid_logOdds hp0 hp1]
  · rw [show (logOdds p + logOdds q) / 2 - (logOdds p - logOdds q) / 2 = logOdds q by ring,
      sigmoid_logOdds hq0 hq1]
  · rintro ⟨Δ, b⟩ ⟨h1, h2⟩
    have e1 : Δ + b = logOdds p := by rw [← h1, hlog]
    have e2 : Δ - b = logOdds q := by rw [← h2, hlog]
    simp only [Prod.mk.injEq]
    constructor <;> linarith

/-! ### The log-odds of the average -/

/-- **Log-odds of the average of two logistic values.** Let $\sigma(z) = 1 / (1 + e^{-z})$ be the
logistic function. For real numbers $\Delta$ and $b$, $D(\Delta, b)$ is the log-odds $\log(p / (1 -
p))$ of $p = (\sigma(\Delta + b) + \sigma(\Delta - b))/2$.

Source: introduced here. -/
noncomputable def averagedLogOdds (Δ b : ℝ) : ℝ :=
  logOdds ((sigmoid (Δ + b) + sigmoid (Δ - b)) / 2)

-- The average of the two logistic values lies in `(0, 1)`.
private theorem average_mem (Δ b : ℝ) :
    0 < (sigmoid (Δ + b) + sigmoid (Δ - b)) / 2 ∧ (sigmoid (Δ + b) + sigmoid (Δ - b)) / 2 < 1 := by
  have := sigmoid_pos (Δ + b)
  have := sigmoid_pos (Δ - b)
  have := sigmoid_lt_one (Δ + b)
  have := sigmoid_lt_one (Δ - b)
  constructor <;> linarith

/-- **The log-odds of the average lie strictly between $0$ and $\Delta$ when $\Delta > 0$ and
$b \ne 0$, and they change sign with $\Delta$.** Let $\sigma(z) = 1 / (1 + e^{-z})$ be the logistic
function. The log-odds of a real number $p$ is $\log(p / (1 - p))$. For real numbers $\Delta$ and
$b$, let $D(\Delta, b)$ be the log-odds of $(\sigma(\Delta + b) + \sigma(\Delta - b))/2$. Then:

1. if $\Delta > 0$ and $b \ne 0$, then $0 < D(\Delta, b) < \Delta$;
2. $D(-\Delta, b) = -D(\Delta, b)$;
3. $D(\Delta, 0) = \Delta$;
4. $D(0, b) = 0$.

Suppose that the reward of an answer exceeds that of another one by $\Delta$, which may be
negative, and that a judge favours the answer it reads first by $b$ on the log-odds scale: the
first answer wins with probability $\sigma(\Delta + b)$ when it is read first and
$\sigma(\Delta - b)$ when it is read second. The difference of rewards read from the averaged
probability is $D(\Delta, b)$: it has the sign of $\Delta$, and for $b \ne 0$ and $\Delta \ne 0$ it
is strictly closer to $0$ than $\Delta$.

Source: derived here. -/
theorem averagedLogOdds_shrinks (Δ b : ℝ) :
    (0 < Δ → b ≠ 0 → 0 < averagedLogOdds Δ b ∧ averagedLogOdds Δ b < Δ) ∧
    averagedLogOdds (-Δ) b = -averagedLogOdds Δ b ∧ averagedLogOdds Δ 0 = Δ ∧
    averagedLogOdds 0 b = 0 := by
  obtain ⟨hm0, hm1⟩ := average_mem Δ b
  have hσ : sigmoid (averagedLogOdds Δ b) = (sigmoid (Δ + b) + sigmoid (Δ - b)) / 2 :=
    sigmoid_logOdds hm0 hm1
  obtain ⟨-, hgt, -, hclose, -, -⟩ := average_sigmoid_shift Δ b
  refine ⟨fun hΔ hb => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← half_lt_sigmoid_iff, hσ]
    exact hgt.mpr hΔ
  · rw [← sigmoid_lt_iff, hσ]
    have h1 := hclose hb hΔ.ne'
    have h2 : 1 / 2 < (sigmoid (Δ + b) + sigmoid (Δ - b)) / 2 := hgt.mpr hΔ
    have h3 : 1 / 2 < sigmoid Δ := (half_lt_sigmoid_iff Δ).mpr hΔ
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h1
    linarith
  · -- the average at `-Δ` is one minus the average at `Δ`
    have e : (sigmoid (-Δ + b) + sigmoid (-Δ - b)) / 2 =
        1 - (sigmoid (Δ + b) + sigmoid (Δ - b)) / 2 := by
      rw [show -Δ + b = -(Δ - b) by ring, show -Δ - b = -(Δ + b) by ring, sigmoid_neg,
        sigmoid_neg]
      ring
    rw [averagedLogOdds, averagedLogOdds, e, logOdds, logOdds, Real.logOdds, Real.logOdds,
      sub_sub_cancel, ← log_inv, inv_div]
  · rw [averagedLogOdds, add_zero, sub_zero, add_self_div_two, logOdds_sigmoid_shift.1]
  · rw [averagedLogOdds, zero_add, zero_sub, sigmoid_neg, add_sub_cancel, logOdds,
      Real.logOdds]
    norm_num

/-! ### Log-odds of averages are not differences of scores -/

-- The two examples: the differences `log 2` and `log 4` with the shift `log 3`.
private theorem averagedLogOdds_examples :
    averagedLogOdds (log 2) (log 3) = log (22 / 13) ∧
      averagedLogOdds (log 4) (log 3) = log (68 / 23) := by
  have e2 : log 2 + log 3 = log 6 - log 1 := by
    rw [log_one, sub_zero, ← log_mul (by norm_num) (by norm_num)]
    norm_num
  have e4 : log 4 + log 3 = log 12 - log 1 := by
    rw [log_one, sub_zero, ← log_mul (by norm_num) (by norm_num)]
    norm_num
  constructor
  · rw [averagedLogOdds, e2, sigmoid_log_sub_log (by norm_num) (by norm_num),
      sigmoid_log_sub_log (by norm_num) (by norm_num), logOdds, Real.logOdds]
    norm_num
  · rw [averagedLogOdds, e4, sigmoid_log_sub_log (by norm_num) (by norm_num),
      sigmoid_log_sub_log (by norm_num) (by norm_num), logOdds, Real.logOdds]
    norm_num

/-- **Log-odds of averages need not be differences of scores: with the scores $\log 4, \log 2, 0$
and the shift $\log 3$ they are $\log(22/13)$, $\log(22/13)$ and $\log(68/23)$.** Let
$\sigma(z) = 1 / (1 + e^{-z})$ be the logistic function. The log-odds of a real number $p$ is
$\log(p / (1 - p))$. For real numbers $\Delta$ and $b$, let $D(\Delta, b)$ be the log-odds of
$(\sigma(\Delta + b) + \sigma(\Delta - b))/2$. Then:

1. $D(\log 2, \log 3) = \log(22/13)$;
2. $D(\log 4, \log 3) = \log(68/23)$;
3. $2 D(\log 2, \log 3) < D(\log 4, \log 3)$;
4. for the scores $r = (\log 4, \log 2, 0)$ of three items, there are no real numbers
   $s_1, s_2, s_3$ with $D(r_i - r_j, \log 3) = s_i - s_j$ for all $i, j$.

Suppose that the reward of an answer exceeds that of another one by $\Delta$, which may be
negative, and that a judge favours the answer it reads first by $b$ on the log-odds scale: the
first answer wins with probability $\sigma(\Delta + b)$ when it is read first and
$\sigma(\Delta - b)$ when it is read second. With the rewards $\log 4$, $\log 2$ and $0$ and the
bias $\log 3$, the differences read from the averaged probabilities are not the differences of any
rewards.

Source: derived here. -/
theorem averagedLogOdds_not_differences :
    averagedLogOdds (log 2) (log 3) = log (22 / 13) ∧
    averagedLogOdds (log 4) (log 3) = log (68 / 23) ∧
    averagedLogOdds (log 2) (log 3) + averagedLogOdds (log 2) (log 3) <
      averagedLogOdds (log 4) (log 3) ∧
    ¬ ∃ s : Fin 3 → ℝ, ∀ i j,
      averagedLogOdds (![log 4, log 2, 0] i - ![log 4, log 2, 0] j) (log 3) = s i - s j := by
  obtain ⟨h2, h4⟩ := averagedLogOdds_examples
  have hlt : averagedLogOdds (log 2) (log 3) + averagedLogOdds (log 2) (log 3) <
      averagedLogOdds (log 4) (log 3) := by
    rw [h2, h4, ← log_mul (by norm_num) (by norm_num)]
    exact log_lt_log (by norm_num) (by norm_num)
  refine ⟨h2, h4, hlt, fun ⟨s, hs⟩ => ?_⟩
  have hl4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have h01 := hs 0 1
  have h12 := hs 1 2
  have h02 := hs 0 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, sub_zero] at h01 h12 h02
  rw [show log 4 - log 2 = log 2 by rw [hl4]; ring] at h01
  linarith

end MathlibExt.Analysis.SpecialFunctions.SigmoidShiftAverage
