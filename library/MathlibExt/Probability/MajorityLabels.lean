/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Probability.Statistics.BernoulliMLE
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.Analysis.SpecialFunctions.SigmoidLogOdds

/-!
# What a reward model learns from majority labels

Each pair of answers is judged by three raters and only the majority label is kept. Which rewards
does a reward model fitted to these labels learn?

**Setting.** Three raters compare two answers whose rewards differ by $\Delta$. Each prefers the
first answer with probability $\sigma(\Delta) = 1/(1 + e^{-\Delta})$, independently, all with the
same reward. The majority label is the preference of at least two of them; it prefers the first
answer with probability $M(\sigma(\Delta))$, where $M(p) = p^2(3 - 2p)$, and its log-odds are
$L(\Delta)$. Majority labels always mean majorities of three raters here.

* `voteLaw`: the law of independent votes for two answers.
* `majorityThree`: the probability $M(p)$ that the majority of three votes is for the first answer.
* `labelLogOdds`: the log-odds $L(\Delta)$ of the majority label.
* `labelLogOdds_eq`: $L(\Delta) = 2\Delta + \log\frac{e^\Delta + 3}{3e^\Delta + 1}$, odd and
  strictly increasing, with $\frac{3}{2}\Delta < L(\Delta) < 2\Delta$ for $\Delta > 0$ and the
  slopes $3/2$ at $0$ and $2$ at infinity.
* `labelLogOdds_add`: $L(a) + L(b) < L(a + b)$ for $a, b > 0$, so that no reward function gives the
  majority labels of three answers with different rewards in the logistic form.
* `pairwise_fit`: fitted to one pair, the logistic difference is $L(\Delta)$, of the sign of
  $\Delta$ and between $3/2$ and $2$ times it.
* `vote_share_mean`: the mean share of independent votes for the first answer is the probability of
  one vote.

**Reading.** Majority labels keep the order of the answers but inflate their differences, by a
factor between $3/2$ and $2$ that depends on the difference. For rewards $0$, $\log 2$ and $2\log 2$
the label odds are $20/7$ for each step and $112/13$ for the extremes, more than $(20/7)^2 =
400/49$, so no reward function explains the three labels. The share of the votes, instead of the
majority, has mean $\sigma(\Delta)$ exactly. Nothing is claimed on other numbers of raters, raters
with different rewards, dependent raters, or finite samples.

## References

* D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University
  Press (2003) (not read; unverified).
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August
  16, 2024, §17.2, p. 345 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.MajorityLabels

open Finset Real Filter Topology

/-- **The law of independent votes.** For a real number $p$ and $k$ votes, each for the first or the
second of two answers, a tuple $v$ of votes gets the weight $\prod_i w(v_i)$, where $w$ is $p$ for a
vote for the first answer and $1 - p$ for a vote for the second. For $0 \le p \le 1$ this is the law
of $k$ independent votes, each for the first answer with probability $p$.

Source: `Statistics.BernoulliMLE.bernoulliLikelihood`, with the arguments in the other order. -/
noncomputable abbrev voteLaw (p : ℝ) {k : ℕ} (v : Fin k → Bool) : ℝ :=
  MathlibExt.Probability.Statistics.BernoulliMLE.bernoulliLikelihood v p

/-- **The probability that the majority of three votes is for the first answer.** For a real number
$p$, $M(p)$ is the total weight of the tuples of three votes in which at least two votes are for the
first answer, a tuple $v$ having the weight $\prod_i w(v_i)$ with $w$ equal to $p$ for a vote for
the first answer and $1 - p$ for a vote for the second; for $0 \le p \le 1$ it is the probability
that the majority of three independent votes, each for the first answer with probability $p$, is for
the first answer.

Source: introduced here. -/
noncomputable def majorityThree (p : ℝ) : ℝ :=
  ∑ v : Fin 3 → Bool, voteLaw p v * if 1 < (univ.filter fun i => v i = true).card then 1 else 0

/-- **The log-odds of the majority label of three raters.** Three raters compare two answers whose
rewards differ by $\Delta$: each prefers the first answer with probability $\sigma(\Delta)$, where
$\sigma(t) = 1/(1 + e^{-t})$, independently of the others, and the majority label is the preference
of at least two of them. The log-odds of the label are
$L(\Delta) = \log\bigl(M(\sigma(\Delta))/M(\sigma(-\Delta))\bigr)$, where $M(p)$ is the total weight
of the tuples of three votes in which at least two votes are for the first answer, a tuple $v$
having the weight $\prod_i w(v_i)$ with $w$ equal to $p$ for a vote for the first answer and $1 - p$
for a vote for the second; for $0 \le p \le 1$ it is the probability that the majority of three
independent votes, each for the first answer with probability $p$, is for the first answer.

Source: introduced here. -/
noncomputable def labelLogOdds (Δ : ℝ) : ℝ :=
  log (majorityThree (sigmoid Δ) / majorityThree (sigmoid (-Δ)))

/-! ### The majority of three votes -/

-- A sum over votes splits at the first vote.
private theorem sum_fun_succ {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ v, F v = ∑ w : Fin n → Bool, (F (Fin.cons true w) + F (Fin.cons false w)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← sum_add_distrib]
  rfl

-- There is one tuple of no votes.
private theorem sum_fun_zero (F : (Fin 0 → Bool) → ℝ) : ∑ v, F v = F Fin.elim0 := by
  rw [Fintype.sum_unique]
  congr 1

-- The majority of three votes as a polynomial.
private theorem majorityThree_eq (p : ℝ) : majorityThree p = p ^ 2 * (3 - 2 * p) := by
  rw [majorityThree]
  simp only [sum_fun_succ, sum_fun_zero, voteLaw, Statistics.BernoulliMLE.bernoulliLikelihood,
    Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_succ]
  have h1 : ∀ a b c : Bool, (univ.filter fun i => (Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0
      : Fin 1 → Bool) : Fin 2 → Bool) : Fin 3 → Bool) i = true).card =
      (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
    decide
  simp only [h1]
  norm_num
  ring

-- The majority is strictly increasing on `[0, 1]`.
private theorem majorityThree_lt {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    majorityThree p < majorityThree q := by
  rw [majorityThree_eq, majorityThree_eq]
  nlinarith [mul_pos (sub_pos.2 hpq) (sub_pos.2 hpq), mul_nonneg hp (sub_nonneg.2 hq),
    mul_nonneg (mul_nonneg hp hp) (sub_nonneg.2 hq), mul_nonneg hp (sub_pos.2 hpq).le,
    mul_nonneg (sub_nonneg.2 hq) (sub_pos.2 hpq).le]

-- The logistic function in terms of `e^Δ`.
private theorem sigmoid_eq_exp (Δ : ℝ) : sigmoid Δ = exp Δ / (exp Δ + 1) := by
  rw [sigmoid_def, exp_neg]
  have := exp_pos Δ
  field_simp

-- The ratio of the label probabilities in terms of `x = e^Δ`.
private theorem ratio_eq (Δ : ℝ) :
    majorityThree (sigmoid Δ) / majorityThree (sigmoid (-Δ)) =
      exp Δ ^ 2 * (exp Δ + 3) / (3 * exp Δ + 1) := by
  have hx := exp_pos Δ
  have h1 : exp Δ + 1 ≠ 0 := by positivity
  have h3 : 3 * exp Δ + 1 ≠ 0 := by positivity
  have eA : (exp Δ / (exp Δ + 1)) ^ 2 * (3 - 2 * (exp Δ / (exp Δ + 1))) =
      exp Δ ^ 2 * (exp Δ + 3) / (exp Δ + 1) ^ 3 := by
    field_simp
    ring
  have eB : (1 - exp Δ / (exp Δ + 1)) ^ 2 * (3 - 2 * (1 - exp Δ / (exp Δ + 1))) =
      (3 * exp Δ + 1) / (exp Δ + 1) ^ 3 := by
    field_simp
    ring
  rw [majorityThree_eq, majorityThree_eq, sigmoid_neg, sigmoid_eq_exp, eA, eB]
  field_simp

-- The log-odds of the label as `2Δ + log ((x + 3)/(3x + 1))`.
private theorem labelLogOdds_formula (Δ : ℝ) :
    labelLogOdds Δ = 2 * Δ + log ((exp Δ + 3) / (3 * exp Δ + 1)) := by
  have hx := exp_pos Δ
  rw [labelLogOdds, ratio_eq, mul_div_assoc, log_mul (by positivity) (by positivity), log_pow,
    log_exp]
  push_cast
  ring

-- The logistic function of the log-odds of the label is the label probability.
private theorem sigmoid_labelLogOdds (Δ : ℝ) :
    sigmoid (labelLogOdds Δ) = majorityThree (sigmoid Δ) := by
  have hA : 0 < majorityThree (sigmoid Δ) := by
    rw [majorityThree_eq]
    have h0 := sigmoid_pos Δ
    have h1 := sigmoid_lt_one Δ
    nlinarith [mul_pos h0 h0]
  have hB : 0 < majorityThree (sigmoid (-Δ)) := by
    rw [majorityThree_eq]
    have h0 := sigmoid_pos (-Δ)
    have h1 := sigmoid_lt_one (-Δ)
    nlinarith [mul_pos h0 h0]
  have hsum : majorityThree (sigmoid Δ) + majorityThree (sigmoid (-Δ)) = 1 := by
    rw [majorityThree_eq, majorityThree_eq, sigmoid_neg]
    ring
  rw [labelLogOdds, log_div hA.ne' hB.ne', sigmoid_log_sub_log hA hB, hsum, div_one]

/-- **When three independent raters prefer the first of two answers with probability
$\sigma(\Delta)$, their majority label prefers it with probability $p^2(3 - 2p)$ for
$p = \sigma(\Delta)$; its log-odds are
$L(\Delta) = 2\Delta + \log\frac{e^\Delta + 3}{3e^\Delta + 1}$, an odd and strictly increasing
function with $\frac{3}{2}\Delta < L(\Delta) < 2\Delta$ for $\Delta > 0$, whose ratio to $\Delta$
tends to $3/2$ at $0$ and to $2$ at infinity.**

Three raters compare two answers whose rewards differ by $\Delta$: each prefers the first answer
with probability $\sigma(\Delta)$, where $\sigma(t) = 1/(1 + e^{-t})$, independently of the others,
and the majority label is the preference of at least two of them. Let $M(p)$ be the total weight of
the tuples of three votes in which at least two votes are for the first answer, a tuple $v$ having
the weight $\prod_i w(v_i)$ with $w$ equal to $p$ for a vote for the first answer and $1 - p$ for a
vote for the second; for $0 \le p \le 1$ it is the probability that the majority of three
independent votes, each for the first answer with probability $p$, is for the first answer, and let
$L(\Delta) = \log\bigl(M(\sigma(\Delta))/M(\sigma(-\Delta))\bigr)$ be the log-odds of the label.

1. For every real $p$, $M(p) = p^2(3 - 2p)$ and $M(p) + M(1 - p) = 1$.
2. For every real $\Delta$, with $x = e^\Delta$,
   $M(\sigma(\Delta))/M(\sigma(-\Delta)) = x^2(x + 3)/(3x + 1)$.
3. For every real $\Delta$, $L(\Delta) = 2\Delta + \log\frac{e^\Delta + 3}{3e^\Delta + 1}$.
4. For every real $\Delta$, $\sigma(L(\Delta)) = M(\sigma(\Delta))$: the label prefers the first
   answer with probability $\sigma(L(\Delta))$.
5. For every real $\Delta$, $L(-\Delta) = -L(\Delta)$.
6. $L$ is strictly increasing.
7. For $\Delta > 0$, $\frac{3}{2}\Delta < L(\Delta) < 2\Delta$.
8. $L(\Delta)/\Delta \to 3/2$ as $\Delta \to 0$ with $\Delta \ne 0$.
9. $L(\Delta)/\Delta \to 2$ as $\Delta \to \infty$.

Source: derived here, except that, for $0 \le p \le 1$, the probability $M(p) = p^2(3 - 2p)$ that a
majority of three is for the first answer is the case of three copies of the error probability of
majority decoding: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*,
Cambridge University Press (2003) (not read; unverified); Y. Polyanskiy and Y. Wu, *Information
Theory: From Coding to Learning*, author edition of August 16, 2024, §17.2, p. 345 (not read;
unverified). -/
theorem labelLogOdds_eq :
    (∀ p : ℝ, majorityThree p = p ^ 2 * (3 - 2 * p) ∧
      majorityThree p + majorityThree (1 - p) = 1) ∧
    (∀ Δ : ℝ, majorityThree (sigmoid Δ) / majorityThree (sigmoid (-Δ)) =
      exp Δ ^ 2 * (exp Δ + 3) / (3 * exp Δ + 1)) ∧
    (∀ Δ : ℝ, labelLogOdds Δ = 2 * Δ + log ((exp Δ + 3) / (3 * exp Δ + 1))) ∧
    (∀ Δ : ℝ, sigmoid (labelLogOdds Δ) = majorityThree (sigmoid Δ)) ∧
    (∀ Δ : ℝ, labelLogOdds (-Δ) = -labelLogOdds Δ) ∧
    StrictMono labelLogOdds ∧
    (∀ Δ : ℝ, 0 < Δ → 3 / 2 * Δ < labelLogOdds Δ ∧ labelLogOdds Δ < 2 * Δ) ∧
    Tendsto (fun Δ => labelLogOdds Δ / Δ) (𝓝[≠] 0) (𝓝 (3 / 2)) ∧
    Tendsto (fun Δ => labelLogOdds Δ / Δ) atTop (𝓝 2) := by
  have hmono : StrictMono labelLogOdds := by
    intro a b hab
    rw [← sigmoid_lt_iff, sigmoid_labelLogOdds, sigmoid_labelLogOdds]
    exact majorityThree_lt (sigmoid_pos a).le (sigmoid_lt hab) (sigmoid_lt_one b).le
  refine ⟨fun p => ⟨majorityThree_eq p, ?_⟩, ratio_eq, labelLogOdds_formula,
    sigmoid_labelLogOdds, fun Δ => ?_, hmono, fun Δ hΔ => ?_, ?_, ?_⟩
  · rw [majorityThree_eq, majorityThree_eq]
    ring
  · -- the label of the reversed pair
    rw [labelLogOdds, labelLogOdds, neg_neg, ← log_inv, inv_div]
  · -- `3/2 Δ < L(Δ) < 2 Δ`
    have hx1 : 1 < exp Δ := one_lt_exp_iff.2 hΔ
    rw [labelLogOdds_formula]
    constructor
    · -- with `s = e^{Δ/2}`, `s (s² + 3) - (3 s² + 1) = (s - 1)³ > 0`
      have hs1 : 1 < exp (Δ / 2) := one_lt_exp_iff.2 (by linarith)
      have hsq : exp Δ = exp (Δ / 2) ^ 2 := by
        rw [← exp_nat_mul]
        congr 1
        ring
      have hlt : exp (-(Δ / 2)) < (exp Δ + 3) / (3 * exp Δ + 1) := by
        rw [exp_neg, inv_eq_one_div, hsq, div_lt_div_iff₀ (exp_pos _) (by positivity)]
        nlinarith [pow_pos (sub_pos.2 hs1) 3]
      have := (lt_log_iff_exp_lt (by positivity)).2 hlt
      linarith
    · have : log ((exp Δ + 3) / (3 * exp Δ + 1)) < 0 :=
        log_neg (by positivity) ((div_lt_one (by positivity)).2 (by linarith))
      linarith
  · -- the slope at `0` is `3/2`
    have hd : HasDerivAt labelLogOdds (3 / 2) 0 := by
      have e : labelLogOdds = fun Δ => 2 * Δ + (log (exp Δ + 3) - log (3 * exp Δ + 1)) := by
        funext Δ
        rw [labelLogOdds_formula, log_div (by positivity) (by positivity)]
      rw [e]
      have h1 := ((hasDerivAt_exp 0).add_const 3).log (by positivity)
      have h2 := (((hasDerivAt_exp 0).const_mul 3).add_const 1).log (by positivity)
      have h3 := ((hasDerivAt_id (0 : ℝ)).const_mul 2).add (h1.sub h2)
      convert h3 using 1
      · rfl
      · rw [Real.exp_zero]
        norm_num
    have h0 : labelLogOdds 0 = 0 := by
      rw [labelLogOdds_formula, exp_zero]
      norm_num
    have := hd.tendsto_slope_zero
    simp only [zero_add, h0, sub_zero, smul_eq_mul] at this
    refine this.congr fun t => ?_
    rw [div_eq_inv_mul]
  · -- the slope at infinity is `2`
    have hb : ∀ Δ : ℝ, 0 < Δ → |log ((exp Δ + 3) / (3 * exp Δ + 1))| ≤ log 3 := by
      intro Δ hΔ
      have hx1 : 1 < exp Δ := one_lt_exp_iff.2 hΔ
      have hlo : 1 / 3 ≤ (exp Δ + 3) / (3 * exp Δ + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have hhi : (exp Δ + 3) / (3 * exp Δ + 1) ≤ 1 :=
        (div_le_one (by positivity)).2 (by linarith)
      have hpos : 0 < (exp Δ + 3) / (3 * exp Δ + 1) := by positivity
      rw [abs_of_nonpos (log_nonpos hpos.le hhi)]
      have := log_le_log (by norm_num) hlo
      rw [one_div, log_inv] at this
      linarith
    have hz : Tendsto (fun Δ => log ((exp Δ + 3) / (3 * exp Δ + 1)) / Δ) atTop (𝓝 0) := by
      have hc : Tendsto (fun Δ : ℝ => log 3 / Δ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero_norm' ?_ hc
      filter_upwards [eventually_gt_atTop 0] with Δ hΔ
      rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hΔ]
      exact div_le_div_of_nonneg_right (hb Δ hΔ) hΔ.le
    have h2 := (tendsto_const_nhds (x := (2 : ℝ))).add hz
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with Δ hΔ
    rw [labelLogOdds_formula]
    field_simp

/-- **The log-odds of majority labels of three raters are superadditive on positive differences, so
that for three answers with different rewards no reward function gives their three majority labels
in the logistic form.**

Three raters compare two answers whose rewards differ by $\Delta$: each prefers the first answer
with probability $\sigma(\Delta)$, where $\sigma(t) = 1/(1 + e^{-t})$, independently of the others,
and the majority label is the preference of at least two of them. Let $L$ be the log-odds of the
label as a function of $\Delta$, and let $M(p)$ be the total weight of the tuples of three votes in
which at least two votes are for the first answer, a tuple $v$ having the weight $\prod_i w(v_i)$
with $w$ equal to $p$ for a vote for the first answer and $1 - p$ for a vote for the second; for
$0 \le p \le 1$ it is the probability that the majority of three independent votes, each for the
first answer with probability $p$, is for the first answer. The label prefers the first answer with
probability $M(\sigma(\Delta))$.

1. For all real $a$ and $b$, with $x = e^a$ and $y = e^b$,
   $L(a + b) - L(a) - L(b) = \log\bigl(1 + 6(x - 1)(y - 1)(xy - 1)/D\bigr)$, where
   $D = (x + 3)(y + 3)(3xy + 1)$.
2. If $a > 0$ and $b > 0$, then $L(a) + L(b) < L(a + b)$.
3. Let $r$ be a real function on a set $Y$ and $y_1, y_2, y_3$ elements of $Y$ with
   $r(y_1) < r(y_2) < r(y_3)$. There is no real function $r'$ on $Y$ with
   $\sigma(r'(y_j) - r'(y_i)) = M(\sigma(r(y_j) - r(y_i)))$ for the three pairs $(i, j) = (1, 2)$,
   $(2, 3)$ and $(1, 3)$.

Source: derived here. -/
theorem labelLogOdds_add :
    (∀ a b : ℝ, labelLogOdds (a + b) - labelLogOdds a - labelLogOdds b =
      log (1 + 6 * (exp a - 1) * (exp b - 1) * (exp (a + b) - 1) /
        ((exp a + 3) * (exp b + 3) * (3 * exp (a + b) + 1)))) ∧
    (∀ a b : ℝ, 0 < a → 0 < b → labelLogOdds a + labelLogOdds b < labelLogOdds (a + b)) ∧
    (∀ {Y : Type*} (r : Y → ℝ) (y₁ y₂ y₃ : Y), r y₁ < r y₂ → r y₂ < r y₃ →
      ¬ ∃ r' : Y → ℝ, sigmoid (r' y₂ - r' y₁) = majorityThree (sigmoid (r y₂ - r y₁)) ∧
        sigmoid (r' y₃ - r' y₂) = majorityThree (sigmoid (r y₃ - r y₂)) ∧
        sigmoid (r' y₃ - r' y₁) = majorityThree (sigmoid (r y₃ - r y₁))) := by
  have hid : ∀ a b : ℝ, labelLogOdds (a + b) - labelLogOdds a - labelLogOdds b =
      log (1 + 6 * (exp a - 1) * (exp b - 1) * (exp (a + b) - 1) /
        ((exp a + 3) * (exp b + 3) * (3 * exp (a + b) + 1))) := by
    intro a b
    have ha := exp_pos a
    have hb := exp_pos b
    rw [labelLogOdds_formula, labelLogOdds_formula, labelLogOdds_formula, exp_add]
    have e : 1 + 6 * (exp a - 1) * (exp b - 1) * (exp a * exp b - 1) /
        ((exp a + 3) * (exp b + 3) * (3 * (exp a * exp b) + 1)) =
        (exp a * exp b + 3) / (3 * (exp a * exp b) + 1) /
          ((exp a + 3) / (3 * exp a + 1) * ((exp b + 3) / (3 * exp b + 1))) := by
      field_simp
      ring
    have hR : log ((exp a * exp b + 3) / (3 * (exp a * exp b) + 1) /
        ((exp a + 3) / (3 * exp a + 1) * ((exp b + 3) / (3 * exp b + 1)))) =
        log ((exp a * exp b + 3) / (3 * (exp a * exp b) + 1)) -
          log ((exp a + 3) / (3 * exp a + 1)) - log ((exp b + 3) / (3 * exp b + 1)) := by
      rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
      ring
    rw [e, hR]
    ring
  have hsup : ∀ a b : ℝ, 0 < a → 0 < b →
      labelLogOdds a + labelLogOdds b < labelLogOdds (a + b) := by
    intro a b ha hb
    have hxa : 1 < exp a := one_lt_exp_iff.2 ha
    have hxb : 1 < exp b := one_lt_exp_iff.2 hb
    have hxab : 1 < exp (a + b) := one_lt_exp_iff.2 (by linarith)
    have hpos : 0 < log (1 + 6 * (exp a - 1) * (exp b - 1) * (exp (a + b) - 1) /
        ((exp a + 3) * (exp b + 3) * (3 * exp (a + b) + 1))) := by
      refine log_pos ?_
      have : 0 < 6 * (exp a - 1) * (exp b - 1) * (exp (a + b) - 1) /
          ((exp a + 3) * (exp b + 3) * (3 * exp (a + b) + 1)) := by
        apply div_pos
        · have h1 : 0 < exp a - 1 := by linarith
          have h2 : 0 < exp b - 1 := by linarith
          have h3 : 0 < exp (a + b) - 1 := by linarith
          positivity
        · positivity
      linarith
    have := hid a b
    linarith
  refine ⟨hid, hsup, fun {Y} r y₁ y₂ y₃ h12 h23 => ?_⟩
  rintro ⟨r', h21, h32, h31⟩
  -- each fitted difference is the log-odds of the label
  have hfit : ∀ s t : ℝ, sigmoid s = majorityThree (sigmoid t) → s = labelLogOdds t :=
    fun s t h => by rw [← sigmoid_inj, h, sigmoid_labelLogOdds]
  have h := hsup (r y₂ - r y₁) (r y₃ - r y₂) (by linarith) (by linarith)
  rw [← hfit _ _ h21, ← hfit _ _ h32,
    show r y₂ - r y₁ + (r y₃ - r y₂) = r y₃ - r y₁ by ring, ← hfit _ _ h31] at h
  linarith

/-- **Fitted to the majority label of three raters on one pair of answers, the logistic difference
is $L(\Delta)$: it has the sign of $\Delta$ and lies strictly between $3/2$ and $2$ times $\Delta$
for $\Delta \ne 0$, so that the fitted difference divided by $\beta > 0$ is the true difference
divided by some $\beta'$ with $\beta/2 < \beta' < 2\beta/3$.**

Three raters compare two answers whose rewards differ by $\Delta$: each prefers the first answer
with probability $\sigma(\Delta)$, where $\sigma(t) = 1/(1 + e^{-t})$, independently of the others,
and the majority label is the preference of at least two of them. Let $L(\Delta)$ be the log-odds of
the label, and let $M(p)$ be the total weight of the tuples of three votes in which at least two
votes are for the first answer, a tuple $v$ having the weight $\prod_i w(v_i)$ with $w$ equal to $p$
for a vote for the first answer and $1 - p$ for a vote for the second; for $0 \le p \le 1$ it is the
probability that the majority of three independent votes, each for the first answer with probability
$p$, is for the first answer.

1. For every real $t$, $\sigma(t) = M(\sigma(\Delta))$ if and only if $t = L(\Delta)$.
2. If $\Delta > 0$ then $L(\Delta) > 0$, and if $\Delta < 0$ then $L(\Delta) < 0$.
3. If $\Delta \ne 0$, then $3/2 < L(\Delta)/\Delta < 2$.
4. If $\Delta \ne 0$ and $\beta > 0$, then $\beta' = \beta\Delta/L(\Delta)$ satisfies
   $L(\Delta)/\beta = \Delta/\beta'$ and $\beta/2 < \beta' < 2\beta/3$.

Source: derived here. -/
theorem pairwise_fit (Δ : ℝ) :
    (∀ t : ℝ, sigmoid t = majorityThree (sigmoid Δ) ↔ t = labelLogOdds Δ) ∧
    (0 < Δ → 0 < labelLogOdds Δ) ∧ (Δ < 0 → labelLogOdds Δ < 0) ∧
    (Δ ≠ 0 → 3 / 2 < labelLogOdds Δ / Δ ∧ labelLogOdds Δ / Δ < 2) ∧
    (∀ β : ℝ, Δ ≠ 0 → 0 < β → labelLogOdds Δ / β = Δ / (β * Δ / labelLogOdds Δ) ∧
      β / 2 < β * Δ / labelLogOdds Δ ∧ β * Δ / labelLogOdds Δ < 2 * β / 3) := by
  obtain ⟨-, -, -, -, hodd, hmono, hbd, -, -⟩ := labelLogOdds_eq
  have h0 : labelLogOdds 0 = 0 := by
    have := hodd 0
    rw [neg_zero] at this
    linarith
  -- the slope `L(Δ)/Δ` lies strictly between `3/2` and `2` for `Δ ≠ 0`
  have hslope : Δ ≠ 0 → 3 / 2 < labelLogOdds Δ / Δ ∧ labelLogOdds Δ / Δ < 2 := by
    intro hΔ
    rcases lt_or_gt_of_ne hΔ with hn | hp
    · obtain ⟨h1, h2⟩ := hbd (-Δ) (by linarith)
      rw [hodd] at h1 h2
      constructor
      · rw [lt_div_iff_of_neg hn]
        linarith
      · rw [div_lt_iff_of_neg hn]
        linarith
    · obtain ⟨h1, h2⟩ := hbd Δ hp
      constructor
      · rw [lt_div_iff₀ hp]
        linarith
      · rw [div_lt_iff₀ hp]
        linarith
  refine ⟨fun t => ?_, fun hΔ => h0 ▸ hmono hΔ, fun hΔ => h0 ▸ hmono hΔ, hslope,
    fun β hΔ hβ => ?_⟩
  · rw [← sigmoid_labelLogOdds, sigmoid_inj]
  · obtain ⟨h1, h2⟩ := hslope hΔ
    have hL : labelLogOdds Δ ≠ 0 := by
      intro h
      rw [h, zero_div] at h1
      linarith
    have hq : 0 < labelLogOdds Δ / Δ := by linarith
    have e : β * Δ / labelLogOdds Δ = β / (labelLogOdds Δ / Δ) := by
      field_simp
    refine ⟨by field_simp, ?_, ?_⟩
    · rw [e, lt_div_iff₀ hq]
      nlinarith
    · rw [e, div_lt_iff₀ hq]
      nlinarith

-- One vote is for the first answer with probability `p`.
private theorem sum_voteLaw_eval {k : ℕ} (p : ℝ) (i : Fin k) :
    ∑ v : Fin k → Bool, voteLaw p v * (if v i then 1 else 0) = p := by
  set g : Fin k → Bool → ℝ := fun j b =>
    if j = i then (if b then p else 0) else (if b then p else 1 - p) with hg
  have e : ∀ v : Fin k → Bool, voteLaw p v * (if v i then 1 else 0) = ∏ j, g j (v j) := by
    intro v
    rw [voteLaw, Statistics.BernoulliMLE.bernoulliLikelihood, ← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ _ (mem_univ i)]
    have hrest : ∏ j ∈ univ.erase i, g j (v j) = ∏ j ∈ univ.erase i, (if v j then p else 1 - p) :=
      prod_congr rfl fun j hj => by simp [hg, ne_of_mem_erase hj]
    rw [hrest]
    simp only [hg, ↓reduceIte]
    cases v i <;> simp
  rw [sum_congr rfl fun v _ => e v, ← Fintype.prod_sum g]
  rw [Fintype.prod_eq_single i fun j hj => by simp [hg, hj]]
  simp [hg]

/-- **The mean share of $k \ge 1$ independent votes for the first answer is the probability $p$ of
one vote.** For $k \ge 1$ and every real $p$, the sum over the tuples $v$ of $k$ votes of
$\prod_i w(v_i)$ times the share of the votes for the first answer is $p$, where $w$ is $p$ for a
vote for the first answer and $1 - p$ for a vote for the second. For $p = \sigma(\Delta)$ the share
of the votes of $k$ independent raters has mean $\sigma(\Delta)$.

Source: derived here. -/
theorem vote_share_mean {k : ℕ} (hk : 1 ≤ k) (p : ℝ) :
    ∑ v : Fin k → Bool, voteLaw p v * ((univ.filter fun i => v i = true).card / k : ℝ) = p := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact this.ne'
  have e : ∀ v : Fin k → Bool, voteLaw p v * ((univ.filter fun i => v i = true).card / k : ℝ) =
      (1 / (k : ℝ)) * ∑ i, voteLaw p v * (if v i then 1 else 0) := by
    intro v
    rw [natCast_card_filter, ← mul_sum]
    field_simp
  rw [sum_congr rfl fun v _ => e v, ← mul_sum, sum_comm]
  simp only [sum_voteLaw_eval, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end MathlibExt.Probability.MajorityLabels
