/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import MathlibExt.Analysis.SpecialFunctions.SigmoidLogOdds

/-!
# Ties counted as half wins

Comparisons of two answers often end in a tie. A common habit counts a tie as half a win for each
side and then fits scores to these half-win rates as if there were no ties. This module computes
what the half-win rate is in two classical models of ties, for the difference $D$ of the scores of
two players, and what fitting it with the logistic function does to the scores.

In the first model, with a tie parameter $\nu \ge 0$, a win, a tie and a loss have probabilities
proportional to $e^{D/2}$, $\nu$ and $e^{-D/2}$. The half-win rate, the probability of a win plus
half the probability of a tie, is $\sigma(L_\nu(D))$, with $\sigma(x) = 1/(1 + e^{-x})$ and
$$L_\nu(D) = \log\bigl(e^{D/2} + \nu/2\bigr) - \log\bigl(e^{-D/2} + \nu/2\bigr).$$
For $\nu \ge 0$ the function $L_\nu$ is odd and strictly increasing, $L_0(D) = D$ and
$L_2(D) = D/2$; for $D > 0$, $0 < L_\nu(D)$, $L_\nu(D) < D$ if $\nu > 0$, $D/2 < L_\nu(D)$ if
$\nu < 2$, $L_\nu(D) < D/2$ if $\nu > 2$, and $L_\nu(D) - D/2 \to \log(2/\nu)$ as $D \to \infty$
if $\nu > 0$.

For $\nu \ge 0$ and $D_1, D_2, D_1 + D_2$ all nonzero, $L_\nu(D_1 + D_2) = L_\nu(D_1) + L_\nu(D_2)$
if and only if $\nu = 0$ or $\nu = 2$. Hence, when the responses to some prompt have three different
scores, the half-win rates follow a Bradley–Terry model if and only if $\nu = 0$ or $\nu = 2$, and
for $\nu = 2$ the rewards of the Bradley–Terry models that fit them are half the scores plus a
function of the prompt.

In the second model, with a threshold $\eta$, a win and a loss have probabilities
$\sigma(D - \eta)$ and $\sigma(-D - \eta)$ and a tie has the remaining probability. For every real
$\eta$ its half-win rate is that of the first model at the difference $2D$ with
$\nu = 2\cosh\eta$; so for $D > 0$ its log-odds lies in $(0, D]$, with $D$ exactly when $\eta = 0$.

Counting ties as half wins thus keeps the order of two players and, for $\nu > 0$, shrinks the
differences: for $D > 0$ and $0 < \nu < 2$ the log-odds lies strictly between $D/2$ and $D$. When
three scores differ, the scores fitted from different pairs disagree unless $\nu$ is $0$ or $2$.
Nothing is claimed on fits from finitely many comparisons.

## References

* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023 (not read;
  unverified).
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024 (not
  read; unverified).
* R. R. Davidson, *On Extending the Bradley–Terry Model to Accommodate Ties in Paired Comparison
  Experiments*, Journal of the American Statistical Association 65, 1970, 317–328 (not read;
  unverified).
* P. V. Rao and L. L. Kupper, *Ties in Paired-Comparison Experiments: A Generalization of the
  Bradley–Terry Model*, Journal of the American Statistical Association 62, 1967, 194–204 (not
  read; unverified).
-/

@[expose] public section

open Real Filter Topology

namespace Cslib.MachineLearning.TiesAsHalfWins

-- The half-win rate in the first model: the probability of a win plus half the probability of a
-- tie, when a win, a tie and a loss have weights `exp (D / 2)`, `ν` and `exp (-D / 2)`.
@[nolint docBlame]
noncomputable def davidsonHalfWin (ν D : ℝ) : ℝ :=
  exp (D / 2) / (exp (D / 2) + ν + exp (-D / 2)) +
    ν / (exp (D / 2) + ν + exp (-D / 2)) / 2

-- The log-odds of the half-win rate in the first model.
@[nolint docBlame]
noncomputable def halfWinLogOdds (ν D : ℝ) : ℝ :=
  log (exp (D / 2) + ν / 2) - log (exp (-D / 2) + ν / 2)

-- The weight `exp (-D / 2)` is the inverse of `exp (D / 2)`.
private theorem exp_neg_half (D : ℝ) : exp (-D / 2) = (exp (D / 2))⁻¹ := by
  rw [neg_div, exp_neg]

/-- **For $\nu \ge 0$, the half-win rate of the tie model with weights $e^{D/2}$, $\nu$, $e^{-D/2}$
is $\sigma(L_\nu(D))$ with $L_\nu(D) = \log(e^{D/2} + \nu/2) - \log(e^{-D/2} + \nu/2)$; $L_\nu$ is
odd, strictly increasing for $\nu \ge 0$, $L_0(D) = D$, $L_2(D) = D/2$, and for $D > 0$:
$0 < L_\nu(D)$ if $\nu \ge 0$, $L_\nu(D) < D$ if $\nu > 0$, $D/2 < L_\nu(D)$ if $0 \le \nu < 2$,
$L_\nu(D) < D/2$ if $\nu > 2$, and $L_\nu(D) - D/2 \to \log(2/\nu)$ as $D \to \infty$ if
$\nu > 0$.** For real numbers $\nu$ and $D$ let $Z = e^{D/2} + \nu + e^{-D/2}$, let the half-win
rate be $h_\nu(D) = e^{D/2}/Z + (\nu/Z)/2$, the probability of a win plus half the probability of a
tie when a win, a tie and a loss have probabilities $e^{D/2}/Z$, $\nu/Z$ and $e^{-D/2}/Z$, and let
$L_\nu(D) = \log(e^{D/2} + \nu/2) - \log(e^{-D/2} + \nu/2)$, with $\sigma(x) = 1/(1 + e^{-x})$.
Then:

1. $\sigma(L_\nu(D)) = h_\nu(D)$ for $\nu \ge 0$ and every $D$;
2. $L_\nu(-D) = -L_\nu(D)$ for every $\nu$ and $D$, where for $\nu < 0$ the logarithm of a negative
   number is that of its absolute value and $\log 0 = 0$;
3. $L_\nu$ is strictly increasing for $\nu \ge 0$;
4. $L_0(D) = D$ and $L_2(D) = D/2$ for every $D$;
5. for $D > 0$: $0 < L_\nu(D)$ if $\nu \ge 0$; $L_\nu(D) < D$ if $\nu > 0$;
   $D/2 < L_\nu(D)$ if $0 \le \nu < 2$; and $L_\nu(D) < D/2$ if $\nu > 2$;
6. $L_\nu(D) - D/2 \to \log(2/\nu)$ as $D \to \infty$, for $\nu > 0$.

Source: derived here, except the case $\nu = 0$ of items 1 and 4, the Bradley–Terry probability
$e^{D/2}/(e^{D/2} + e^{-D/2}) = \sigma(D)$: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S.
Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward
Model*, NeurIPS 2023, Section 3, equation (1), and Section 4, which notes that the model depends
only on the reward difference, $p^*(y_1 \succ y_2 \mid x) = \sigma(r^*(x, y_1) - r^*(x, y_2))$ (not
read; unverified); M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and
R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS
2024, Section 3.1.1, equation (1) (not read; unverified). Background: R. R. Davidson, *On Extending
the Bradley–Terry Model to Accommodate Ties in Paired Comparison Experiments*, Journal of the
American Statistical Association 65, 1970, 317–328 (not read; unverified). -/
theorem halfWinLogOdds_davidson :
    (∀ ν D : ℝ, 0 ≤ ν → sigmoid (halfWinLogOdds ν D) = davidsonHalfWin ν D) ∧
    (∀ ν D : ℝ, halfWinLogOdds ν (-D) = -halfWinLogOdds ν D) ∧
    (∀ ν : ℝ, 0 ≤ ν → StrictMono (halfWinLogOdds ν)) ∧
    (∀ D : ℝ, halfWinLogOdds 0 D = D ∧ halfWinLogOdds 2 D = D / 2) ∧
    (∀ ν D : ℝ, 0 < D →
      (0 ≤ ν → 0 < halfWinLogOdds ν D) ∧ (0 < ν → halfWinLogOdds ν D < D) ∧
      (0 ≤ ν → ν < 2 → D / 2 < halfWinLogOdds ν D) ∧
      (2 < ν → halfWinLogOdds ν D < D / 2)) ∧
    (∀ ν : ℝ, 0 < ν →
      Tendsto (fun D ↦ halfWinLogOdds ν D - D / 2) atTop (𝓝 (log (2 / ν)))) := by
  refine ⟨fun ν D hν ↦ ?_, fun ν D ↦ ?_, fun ν hν ↦ ?_, fun D ↦ ⟨?_, ?_⟩, fun ν D hD ↦ ?_,
    fun ν hν ↦ ?_⟩
  · have ha : 0 < exp (D / 2) + ν / 2 := add_pos_of_pos_of_nonneg (exp_pos _) (by linarith)
    have hb : 0 < exp (-D / 2) + ν / 2 := add_pos_of_pos_of_nonneg (exp_pos _) (by linarith)
    have hZ : exp (D / 2) + ν + exp (-D / 2) ≠ 0 := by linarith
    rw [halfWinLogOdds, sigmoid_log_sub_log ha hb, davidsonHalfWin]
    field_simp
    ring
  · simp only [halfWinLogOdds, neg_neg]
    ring
  · intro D₁ D₂ h
    have h1 : exp (D₁ / 2) < exp (D₂ / 2) := exp_lt_exp.mpr (by linarith)
    have h2 : exp (-D₂ / 2) < exp (-D₁ / 2) := exp_lt_exp.mpr (by linarith)
    have h3 := log_lt_log (add_pos_of_pos_of_nonneg (exp_pos (D₁ / 2)) (by linarith))
      (add_lt_add_left h1 (ν / 2))
    have h4 := log_lt_log (add_pos_of_pos_of_nonneg (exp_pos (-D₂ / 2)) (by linarith))
      (add_lt_add_left h2 (ν / 2))
    simp only [halfWinLogOdds]
    linarith
  · simp only [halfWinLogOdds, zero_div, add_zero, log_exp]
    ring
  · have e : exp (D / 2) + 2 / 2 = exp (D / 2) * (exp (-D / 2) + 2 / 2) := by
      rw [exp_neg_half]
      field_simp
      ring
    rw [halfWinLogOdds, e, log_mul (exp_pos _).ne' (by positivity), log_exp]
    ring
  · set e := exp (D / 2) with he
    have he1 : 1 < e := by
      rw [he, ← exp_zero]
      exact exp_lt_exp.mpr (by linarith)
    have he0 : 0 < e := by linarith
    have hinv : e⁻¹ < 1 := inv_lt_one_of_one_lt₀ he1
    have hinv0 : 0 < e⁻¹ := inv_pos.mpr he0
    simp only [halfWinLogOdds, exp_neg_half, ← he]
    refine ⟨fun hν ↦ ?_, fun hν ↦ ?_, fun hν hν2 ↦ ?_, fun hν ↦ ?_⟩
    · have := log_lt_log (by linarith : 0 < e⁻¹ + ν / 2) (by linarith : e⁻¹ + ν / 2 < e + ν / 2)
      linarith
    · have hD : exp D = e * e := by rw [he, ← exp_add]; ring_nf
      have key : (e⁻¹ + ν / 2) * exp D = e + ν / 2 * (e * e) := by
        rw [hD]
        field_simp
      have h := log_lt_log (by positivity : 0 < e + ν / 2)
        (by
          rw [key]
          nlinarith [mul_lt_mul_of_pos_left (show 1 < e * e by nlinarith)
            (show 0 < ν / 2 by linarith)] : e + ν / 2 < (e⁻¹ + ν / 2) * exp D)
      rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at h
      linarith
    · have key : (e⁻¹ + ν / 2) * e = 1 + ν / 2 * e := by field_simp
      have h := log_lt_log (by positivity : 0 < (e⁻¹ + ν / 2) * e)
        (by rw [key]; nlinarith : (e⁻¹ + ν / 2) * e < e + ν / 2)
      rw [log_mul (by positivity) he0.ne', he, log_exp] at h
      linarith
    · have key : (e⁻¹ + ν / 2) * e = 1 + ν / 2 * e := by field_simp
      have h := log_lt_log (by positivity : 0 < e + ν / 2)
        (by rw [key]; nlinarith : e + ν / 2 < (e⁻¹ + ν / 2) * e)
      rw [log_mul (by positivity) he0.ne', he, log_exp] at h
      linarith
  · -- Write the difference as a continuous function of `exp (-D / 2)`, which tends to `0`.
    have hform : ∀ D, halfWinLogOdds ν D - D / 2 =
        log (1 + ν / 2 * exp (-D / 2)) - log (exp (-D / 2) + ν / 2) := by
      intro D
      have e : exp (D / 2) + ν / 2 = exp (D / 2) * (1 + ν / 2 * exp (-D / 2)) := by
        rw [exp_neg_half]
        field_simp
      rw [halfWinLogOdds, e, log_mul (exp_pos _).ne' (by positivity), log_exp]
      ring
    have hu : Tendsto (fun D : ℝ ↦ exp (-D / 2)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const two_pos)
    have hg : ContinuousAt (fun u : ℝ ↦ log (1 + ν / 2 * u) - log (u + ν / 2)) 0 := by
      apply ContinuousAt.sub
      · exact ContinuousAt.log (by fun_prop) (by norm_num)
      · exact ContinuousAt.log (by fun_prop) (by simp [hν.ne'])
    have hlim := hg.tendsto.comp hu
    simp only [Function.comp_def, mul_zero, add_zero, zero_add, log_one, zero_sub] at hlim
    rw [funext hform, show log (2 / ν) = -log (ν / 2) by
      rw [log_div two_ne_zero hν.ne', log_div hν.ne' two_ne_zero]; ring]
    exact hlim

/-- **For $\nu \ge 0$ and nonzero $D_1$, $D_2$, $D_1 + D_2$,
$L_\nu(D_1 + D_2) = L_\nu(D_1) + L_\nu(D_2)$ if and only if $\nu = 0$ or $\nu = 2$; when the
responses to some prompt have three different scores, the half-win rates follow a Bradley–Terry
model if and only if $\nu = 0$ or $\nu = 2$; for $\nu = 2$ the rewards that fit them are half the
scores plus a function of the prompt.** Let
$L_\nu(D) = \log(e^{D/2} + \nu/2) - \log(e^{-D/2} + \nu/2)$ and let
$h_\nu(D) = (e^{D/2} + \nu/2)/(e^{D/2} + \nu + e^{-D/2})$ be the half-win rate of the tie model
with weights $e^{D/2}$, $\nu$, $e^{-D/2}$ for a win, a tie and a loss. Let $X$ be a type of
prompts, $Y$ a type of responses, $s : X \times Y \to \mathbb{R}$ a score, and
$p_\nu(x, y_1, y_2) = h_\nu(s(x, y_1) - s(x, y_2))$.
Then:

1. for $\nu \ge 0$ and real $D_1, D_2$ with $D_1 \ne 0$, $D_2 \ne 0$ and $D_1 + D_2 \ne 0$,
   $L_\nu(D_1 + D_2) = L_\nu(D_1) + L_\nu(D_2)$ if and only if $\nu = 0$ or $\nu = 2$;
2. for $\nu \ge 0$, if some prompt $x$ has responses $y_1, y_2, y_3$ with three different scores
   $s(x, y_1)$, $s(x, y_2)$, $s(x, y_3)$, then $p_\nu$ is a Bradley–Terry preference, that is,
   $p_\nu(x, y_1, y_2) = e^{r(x, y_1)}/(e^{r(x, y_1)} + e^{r(x, y_2)})$ for some reward $r$ and
   all $x, y_1, y_2$, if and only if $\nu = 0$ or $\nu = 2$;
3. a reward $r$ satisfies
   $p_2(x, y_1, y_2) = e^{r(x, y_1)}/(e^{r(x, y_1)} + e^{r(x, y_2)})$ for all $x, y_1, y_2$ if
   and only if there is $c : X \to \mathbb{R}$ with $r(x, y) = s(x, y)/2 + c(x)$ for all $x, y$.

Source: derived here, except the fit $r = s$ of item 2 for $\nu = 0$, where the half-win rates are
the Bradley–Terry preferences of the score: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S.
Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward
Model*, NeurIPS 2023, Section 3, equation (1), and Section 4, which notes that the model depends
only on the reward difference, $p^*(y_1 \succ y_2 \mid x) = \sigma(r^*(x, y_1) - r^*(x, y_2))$ (not
read; unverified); M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and
R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS
2024, Section 3.1.1, equation (1) (not read; unverified). Background: R. R. Davidson, *On Extending
the Bradley–Terry Model to Accommodate Ties in Paired Comparison Experiments*, Journal of the
American Statistical Association 65, 1970, 317–328 (not read; unverified). -/
theorem halfWinLogOdds_add_iff {X Y : Type*} :
    (∀ ν D₁ D₂ : ℝ, 0 ≤ ν → D₁ ≠ 0 → D₂ ≠ 0 → D₁ + D₂ ≠ 0 →
      (halfWinLogOdds ν (D₁ + D₂) = halfWinLogOdds ν D₁ + halfWinLogOdds ν D₂ ↔
        ν = 0 ∨ ν = 2)) ∧
    (∀ (ν : ℝ) (s : X × Y → ℝ), 0 ≤ ν →
      (∃ x y₁ y₂ y₃, s (x, y₁) ≠ s (x, y₂) ∧ s (x, y₂) ≠ s (x, y₃) ∧ s (x, y₁) ≠ s (x, y₃)) →
      (FollowsBradleyTerry (fun x y₁ y₂ ↦ davidsonHalfWin ν (s (x, y₁) - s (x, y₂))) ↔
        ν = 0 ∨ ν = 2)) ∧
    (∀ (s r : X × Y → ℝ),
      (fun x y₁ y₂ ↦ davidsonHalfWin 2 (s (x, y₁) - s (x, y₂))) = bradleyTerry r ↔
        ∃ c : X → ℝ, ∀ x y, r (x, y) = s (x, y) / 2 + c x) := by
  have hT := halfWinLogOdds_davidson
  -- Additivity of the log-odds.
  have hadd : ∀ ν D₁ D₂ : ℝ, 0 ≤ ν → D₁ ≠ 0 → D₂ ≠ 0 → D₁ + D₂ ≠ 0 →
      (halfWinLogOdds ν (D₁ + D₂) = halfWinLogOdds ν D₁ + halfWinLogOdds ν D₂ ↔
        ν = 0 ∨ ν = 2) := by
    intro ν D₁ D₂ hν h1 h2 h12
    have ha : 0 ≤ ν / 2 := by linarith
    have hzw : exp ((D₁ + D₂) / 2) = exp (D₁ / 2) * exp (D₂ / 2) := by rw [add_div, exp_add]
    have hz1 : exp (D₁ / 2) ≠ 1 := fun h ↦ h1 (by linarith [exp_eq_one_iff (D₁ / 2) |>.mp h])
    have hw1 : exp (D₂ / 2) ≠ 1 := fun h ↦ h2 (by linarith [exp_eq_one_iff (D₂ / 2) |>.mp h])
    have hzw1 : exp (D₁ / 2) * exp (D₂ / 2) ≠ 1 := fun h ↦
      h12 (by linarith [exp_eq_one_iff ((D₁ + D₂) / 2) |>.mp (hzw.trans h)])
    simp only [halfWinLogOdds, exp_neg_half, hzw]
    set z := exp (D₁ / 2) with hz
    set w := exp (D₂ / 2) with hw
    set a := ν / 2 with ha'
    have hz0 : 0 < z := exp_pos _
    have hw0 : 0 < w := exp_pos _
    have hP : 0 < (z * w + a) * (z⁻¹ + a) * (w⁻¹ + a) := by positivity
    have hQ : 0 < (z + a) * (w + a) * ((z * w)⁻¹ + a) := by positivity
    have hlog : (log (z * w + a) - log ((z * w)⁻¹ + a) =
        log (z + a) - log (z⁻¹ + a) + (log (w + a) - log (w⁻¹ + a))) ↔
        log ((z * w + a) * (z⁻¹ + a) * (w⁻¹ + a)) =
          log ((z + a) * (w + a) * ((z * w)⁻¹ + a)) := by
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
      constructor <;> intro h <;> linarith
    rw [hlog, log_injOn_pos.eq_iff hP hQ, ← sub_eq_zero]
    have key : (z * w + a) * (z⁻¹ + a) * (w⁻¹ + a) - (z + a) * (w + a) * ((z * w)⁻¹ + a) =
        -(a * (1 - a) * (z - 1) * (w - 1) * (z * w - 1)) / (z * w) := by
      field_simp
      ring
    rw [key, div_eq_zero_iff, neg_eq_zero]
    simp only [mul_eq_zero, sub_eq_zero, hz1, hw1, hzw1, or_false, (mul_pos hz0 hw0).ne']
    constructor
    · rintro (h | h)
      · left
        linarith
      · right
        linarith
    · rintro (h | h)
      · left
        rw [ha', h]
        norm_num
      · right
        rw [ha', h]
        norm_num
  -- Half-win rates that equal Bradley–Terry preferences give log-odds equal to differences.
  have hfit : ∀ (ν : ℝ) (s r : X × Y → ℝ), 0 ≤ ν →
      (fun x y₁ y₂ ↦ davidsonHalfWin ν (s (x, y₁) - s (x, y₂))) = bradleyTerry r →
      ∀ x y y', halfWinLogOdds ν (s (x, y) - s (x, y')) = r (x, y) - r (x, y') := by
    intro ν s r hν hr x y y'
    have h := congrFun (congrFun (congrFun hr x) y) y'
    rw [bradleyTerry_eq_sigmoid, ← hT.1 ν _ hν] at h
    exact sigmoid_injective h
  refine ⟨hadd, fun ν s hν ⟨x, y₁, y₂, y₃, h12, h23, h13⟩ ↦ ⟨?_, ?_⟩, fun s r ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨r, hr⟩
    have hL := hfit ν s r hν hr x
    have e : s (x, y₁) - s (x, y₂) + (s (x, y₂) - s (x, y₃)) = s (x, y₁) - s (x, y₃) := by ring
    refine (hadd ν _ _ hν (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h23)
      (by rw [e]; exact sub_ne_zero.mpr h13)).mp ?_
    rw [e, hL, hL, hL]
    ring
  · rintro (rfl | rfl)
    · refine ⟨s, funext fun x ↦ funext fun y₁ ↦ funext fun y₂ ↦ ?_⟩
      rw [bradleyTerry_eq_sigmoid, ← hT.1 0 _ le_rfl, (hT.2.2.2.1 _).1]
    · refine ⟨fun p ↦ s p / 2, funext fun x ↦ funext fun y₁ ↦ funext fun y₂ ↦ ?_⟩
      rw [bradleyTerry_eq_sigmoid, ← hT.1 2 _ (by norm_num), (hT.2.2.2.1 _).2]
      ring_nf
  · intro hr
    have hL := hfit 2 s r (by norm_num) hr
    by_cases hY : Nonempty Y
    · obtain ⟨y₀⟩ := hY
      refine ⟨fun x ↦ r (x, y₀) - s (x, y₀) / 2, fun x y ↦ ?_⟩
      have := hL x y y₀
      rw [(hT.2.2.2.1 _).2] at this
      linarith
    · exact ⟨fun _ ↦ 0, fun x y ↦ absurd ⟨y⟩ hY⟩
  · rintro ⟨c, hc⟩
    funext x y₁ y₂
    rw [bradleyTerry_eq_sigmoid, hc, hc, ← hT.1 2 _ (by norm_num), (hT.2.2.2.1 _).2]
    ring_nf

/-- **For all real $\eta$ and $D$, the half-win rate
$\sigma(D - \eta) + (1 - \sigma(D - \eta) - \sigma(-D - \eta))/2$ of the tie model with threshold
$\eta$ equals the half-win rate of the tie model with weights $e^{D}$, $2\cosh\eta$, $e^{-D}$, and
it is $\sigma(L)$ with $L = \log(e^{D} + \cosh\eta) - \log(e^{-D} + \cosh\eta)$; for $D > 0$,
$0 < L \le D$, with $L = D$ if and only if $\eta = 0$.** Let $\sigma(x) = 1/(1 + e^{-x})$, let
$L_\nu(D) = \log(e^{D/2} + \nu/2) - \log(e^{-D/2} + \nu/2)$ and let
$h_\nu(D) = e^{D/2}/Z + (\nu/Z)/2$ with $Z = e^{D/2} + \nu + e^{-D/2}$ be the half-win rate of the
tie model with weights $e^{D/2}$, $\nu$, $e^{-D/2}$ for a win, a tie and a loss. For real $\eta$
and $D$:

1. $\sigma(D - \eta) + (1 - \sigma(D - \eta) - \sigma(-D - \eta))/2 = h_{2\cosh\eta}(2D)
   = \sigma(L_{2\cosh\eta}(2D))$;
2. if $D > 0$, then $0 < L_{2\cosh\eta}(2D) \le D$, and $L_{2\cosh\eta}(2D) = D$ if and only if
   $\eta = 0$.

Source: derived here. Background: P. V. Rao and L. L. Kupper, *Ties in Paired-Comparison
Experiments: A Generalization of the Bradley–Terry Model*, Journal of the American Statistical
Association 62, 1967, 194–204 (not read; unverified); R. R. Davidson, *On Extending the
Bradley–Terry Model to Accommodate Ties in Paired Comparison Experiments*, Journal of the American
Statistical Association 65, 1970, 317–328 (not read; unverified). -/
theorem raoKupper_halfWin (η D : ℝ) :
    (sigmoid (D - η) + (1 - sigmoid (D - η) - sigmoid (-D - η)) / 2 =
        davidsonHalfWin (2 * cosh η) (2 * D) ∧
      sigmoid (D - η) + (1 - sigmoid (D - η) - sigmoid (-D - η)) / 2 =
        sigmoid (halfWinLogOdds (2 * cosh η) (2 * D))) ∧
    (0 < D → 0 < halfWinLogOdds (2 * cosh η) (2 * D) ∧
      halfWinLogOdds (2 * cosh η) (2 * D) ≤ D ∧
      (halfWinLogOdds (2 * cosh η) (2 * D) = D ↔ η = 0)) := by
  have hT := halfWinLogOdds_davidson
  have hν : 0 ≤ 2 * cosh η := (mul_pos two_pos (cosh_pos η)).le
  have hid : sigmoid (D - η) + (1 - sigmoid (D - η) - sigmoid (-D - η)) / 2 =
      davidsonHalfWin (2 * cosh η) (2 * D) := by
    have e1 : exp (-(D - η)) = exp η / exp D := by rw [neg_sub, exp_sub]
    have e2 : exp (-(-D - η)) = exp D * exp η := by
      rw [show -(-D - η) = D + η by ring, exp_add]
    have e3 : exp (2 * D / 2) = exp D := by rw [show 2 * D / 2 = D by ring]
    have e4 : exp (-(2 * D) / 2) = (exp D)⁻¹ := by
      rw [show -(2 * D) / 2 = -D by ring, exp_neg]
    have e5 : cosh η = (exp η + (exp η)⁻¹) / 2 := by rw [cosh_eq, exp_neg]
    have hE := exp_pos D
    have hc := exp_pos η
    simp only [sigmoid_def, e1, e2, davidsonHalfWin, e3, e4, e5]
    field_simp
    ring
  refine ⟨⟨hid, by rw [hid, hT.1 _ _ hν]⟩, fun hD ↦ ?_⟩
  have h5 := hT.2.2.2.2.1 (2 * cosh η) (2 * D) (by linarith)
  have hpos := h5.1 hν
  rcases eq_or_ne η 0 with rfl | hη
  · have h2 : halfWinLogOdds (2 * cosh 0) (2 * D) = D := by
      rw [cosh_zero, mul_one, (hT.2.2.2.1 _).2]
      ring
    exact ⟨hpos, h2.le, iff_of_true h2 rfl⟩
  · have hlt : halfWinLogOdds (2 * cosh η) (2 * D) < D := by
      have := h5.2.2.2 (by linarith [one_lt_cosh.mpr hη])
      linarith
    exact ⟨hpos, hlt.le, fun h ↦ absurd h hlt.ne, fun h ↦ absurd h hη⟩

end Cslib.MachineLearning.TiesAsHalfWins
