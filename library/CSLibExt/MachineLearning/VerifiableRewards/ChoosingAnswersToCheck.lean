/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Choosing which answers to check

An automatic judge scores every answer for free but makes errors; a reliable check is expensive, so
only some answers are checked. The answer `a` is checked with probability `p a`, independently of
its reward `R` given the answer, and the estimate of the mean reward from one answer is
`Z = j a + (1{checked} / p a) (R - j a)`, where `j a` is the score of the judge. The law of the
answer and its reward is given by weights `w` on a finite set of outcomes, each with an answer and a
reward. For weights `w ≥ 0`, let `P a` be the weight of the outcomes of the answer `a` and `e a` the
root mean square error of the judge on `a`: `e a² = (∑ w (R - j a)²) / P a`, the sum being over the
outcomes of `a`. The probability `p a` may be `0` only where the judge makes no error (`e a = 0`);
its score is then used without a check.

* **The estimate.** `E Z = E R` for every judge `j`, and
  `Var Z = Var R + ∑ w (1 / p - 1) (R - j)² = Var R + ∑_a P a (1 / p a - 1) e a²`.
* **Which answers to check.** With costs `κ a > 0` and `c > 0`, the probabilities
  `p* a = min(1, c e a / √(κ a))` give the smallest variance among the `p` with `0 ≤ p a ≤ 1`, with
  `p a = 0` only where `e a = 0`, and with a mean cost `∑_a P a κ a p a` at most that of `p*`:
  check with probability proportional to the error of the judge divided by the square root of the
  cost, capped at `1`.
* **The gain.** With unit costs, `∑_a P a = 1`, `∑ P e > 0` and a budget `B > 0` with
  `B e a ≤ ∑ P e` for every `a`, the probabilities `q a = B e a / ∑ P e` minimize
  `∑_a P a e a² / p a` for the budget `B`, with the value `(∑ P e)² / B`; checking every answer with
  probability `B` gives `∑ P e² / B`, larger by `∑_a P a (e a - ∑ P e)² / B`, the variance of the
  error under `P` divided by `B`.

The errors `e a` are those of the true law; estimating them is not treated.

## Statements

* `checked_estimate_variance`: the mean and the variance of the estimate, by outcomes.
* `check_probabilities_optimal`: the sum `∑_a P a e a² / p a` is smallest at `p*`, and the gain over
  checking every answer with the same probability.
* `checked_estimate_variance_min`: the variance by answers, and its minimum at `p*`.

## References

* T. Zrnic and E. J. Candès, *Active Statistical Inference*, International Conference on
  Machine Learning, 2024 (not read; unverified).
-/

@[expose] public section

open Finset MathlibExt.Probability.FiniteProbability

namespace Cslib.MachineLearning.VerifiableRewards

/-! ### The estimate from one answer -/

-- The weights on the pairs (outcome, checked or not) when the answer of the outcome is checked
-- with probability `p`.
@[nolint docBlame]
def checkedLaw {Ω A : Type*} (w : Ω → ℝ) (ans : Ω → A) (p : A → ℝ) (x : Ω × Bool) : ℝ :=
  w x.1 * (if x.2 then p (ans x.1) else 1 - p (ans x.1))

-- The estimate from one answer: the score of the judge, corrected by `(R - j) / p` when the
-- answer is checked.
@[nolint docBlame]
noncomputable def checkedEstimate {Ω A : Type*} (ans : Ω → A) (R : Ω → ℝ) (j p : A → ℝ)
    (x : Ω × Bool) : ℝ :=
  j (ans x.1) + (if x.2 then 1 / p (ans x.1) else 0) * (R x.1 - j (ans x.1))

-- For one outcome, the weighted sum over the two cases (checked or not) of the estimate, and of
-- its squared deviation from a number `μ`.
private theorem sum_bool_check (wω pa ja r μ : ℝ) (h : wω ≠ 0 → pa = 0 → r = ja) :
    (wω * pa * (ja + 1 / pa * (r - ja)) + wω * (1 - pa) * (ja + 0 * (r - ja)) = wω * r) ∧
    (wω * pa * (ja + 1 / pa * (r - ja) - μ) ^ 2 + wω * (1 - pa) * (ja + 0 * (r - ja) - μ) ^ 2 =
      wω * (r - μ) ^ 2 + wω * (1 / pa - 1) * (r - ja) ^ 2) := by
  by_cases hpa : pa = 0
  · by_cases hw : wω = 0
    · subst hw; simp
    · obtain rfl := h hw hpa
      subst hpa; simp
  · constructor
    · field_simp; ring
    · field_simp; ring

/-! ### Optimal probabilities -/

-- At one answer, `e² / p* + (κ / c²) p* ≤ e² / p + (κ / c²) p` for `p* = min(1, c e / √κ)` and
-- every `0 ≤ p ≤ 1` that vanishes only if `e = 0`.
private theorem lagrange_le (e κ c p : ℝ) (he : 0 ≤ e) (hκ : 0 < κ) (hc : 0 < c) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hpe : p = 0 → e = 0) :
    e ^ 2 / min 1 (c * e / Real.sqrt κ) + κ / c ^ 2 * min 1 (c * e / Real.sqrt κ) ≤
      e ^ 2 / p + κ / c ^ 2 * p := by
  have hsκ : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  set s := Real.sqrt κ / c with hs
  have hs0 : 0 < s := div_pos hsκ hc
  have hκc : κ / c ^ 2 = s ^ 2 := by rw [hs, div_pow, hsq]
  have hce : c * e / Real.sqrt κ = e / s := by rw [hs]; field_simp
  rw [hκc, hce]
  rcases he.lt_or_eq with he0 | he0
  · have hp0 : 0 < p := hp0.lt_of_ne fun h ↦ he0.ne' (hpe h.symm)
    rcases le_or_gt 1 (e / s) with h1 | h1
    · -- `p* = 1`: here `e ≥ s`.
      rw [min_eq_left h1]
      have hes : s ≤ e := by rwa [le_div_iff₀ hs0, one_mul] at h1
      have key : e ^ 2 / p + s ^ 2 * p - (e ^ 2 / 1 + s ^ 2 * 1) =
          (1 - p) * (e ^ 2 / p - s ^ 2) := by field_simp; ring
      have h2 : s ^ 2 ≤ e ^ 2 / p := by
        rw [le_div_iff₀ hp0]
        nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 h2)]
    · -- `p* = e / s < 1`: the gap is `(e - s p)² / p`.
      rw [min_eq_right h1.le]
      have key : e ^ 2 / p + s ^ 2 * p - (e ^ 2 / (e / s) + s ^ 2 * (e / s)) =
          (e - s * p) ^ 2 / p := by field_simp; ring
      have : 0 ≤ (e - s * p) ^ 2 / p := div_nonneg (sq_nonneg _) hp0.le
      linarith
  · -- `e = 0`: `p* = 0` and the left side is `0`.
    subst he0
    have h3 : s ^ 2 * min 1 0 = 0 := by simp
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add, h3]
    positivity

-- The optimality of `p* = min(1, c e / √κ)` among the probabilities with at most its budget.
private theorem optimal_aux {A : Type*} [Fintype A] (P e κ : A → ℝ) (hP : ∀ a, 0 ≤ P a)
    (he : ∀ a, 0 ≤ e a) (hκ : ∀ a, 0 < κ a) {c : ℝ} (hc : 0 < c) (p : A → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) (hpe : ∀ a, p a = 0 → e a = 0)
    (hb : ∑ a, P a * κ a * p a ≤ ∑ a, P a * κ a * min 1 (c * e a / Real.sqrt (κ a))) :
    ∑ a, P a * (e a ^ 2 / min 1 (c * e a / Real.sqrt (κ a))) ≤ ∑ a, P a * (e a ^ 2 / p a) := by
  have hsum : ∑ a, (P a * (e a ^ 2 / min 1 (c * e a / Real.sqrt (κ a))) +
        1 / c ^ 2 * (P a * κ a * min 1 (c * e a / Real.sqrt (κ a)))) ≤
      ∑ a, (P a * (e a ^ 2 / p a) + 1 / c ^ 2 * (P a * κ a * p a)) :=
    Finset.sum_le_sum fun a _ ↦ by
      have h := mul_le_mul_of_nonneg_left (lagrange_le (e a) (κ a) c (p a) (he a) (hκ a) hc
        (hp0 a) (hp1 a) (hpe a)) (hP a)
      have e1 : P a * (e a ^ 2 / min 1 (c * e a / Real.sqrt (κ a)) +
          κ a / c ^ 2 * min 1 (c * e a / Real.sqrt (κ a))) =
          P a * (e a ^ 2 / min 1 (c * e a / Real.sqrt (κ a))) +
            1 / c ^ 2 * (P a * κ a * min 1 (c * e a / Real.sqrt (κ a))) := by ring
      have e2 : P a * (e a ^ 2 / p a + κ a / c ^ 2 * p a) =
          P a * (e a ^ 2 / p a) + 1 / c ^ 2 * (P a * κ a * p a) := by ring
      linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have : 1 / c ^ 2 * ∑ a, P a * κ a * p a ≤
      1 / c ^ 2 * ∑ a, P a * κ a * min 1 (c * e a / Real.sqrt (κ a)) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  linarith

/-! ### From outcomes to answers -/

section Answers

variable {Ω A : Type*} [Fintype Ω] [DecidableEq A]

-- The weight of an answer: the sum of the weights of its outcomes.
@[nolint docBlame]
def answerWeight (w : Ω → ℝ) (ans : Ω → A) (a : A) : ℝ := ∑ ω with ans ω = a, w ω

-- The root mean square error of the judge on an answer (`0` when the answer has weight `0`).
@[nolint docBlame]
noncomputable def judgeError (w : Ω → ℝ) (ans : Ω → A) (R : Ω → ℝ) (j : A → ℝ) (a : A) : ℝ :=
  Real.sqrt ((∑ ω with ans ω = a, w ω * (R ω - j a) ^ 2) / answerWeight w ans a)

variable {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (ans : Ω → A) (R : Ω → ℝ) (j : A → ℝ)

include hw

-- `P a e a² = ∑ w (R - j a)²` over the outcomes of `a`; both sides are `0` when `P a = 0`.
private theorem answerWeight_mul_judgeError_sq (a : A) :
    answerWeight w ans a * judgeError w ans R j a ^ 2 =
      ∑ ω with ans ω = a, w ω * (R ω - j a) ^ 2 := by
  have hS : 0 ≤ ∑ ω with ans ω = a, w ω * (R ω - j a) ^ 2 :=
    Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hw ω) (sq_nonneg _)
  have hP : 0 ≤ answerWeight w ans a := Finset.sum_nonneg fun ω _ ↦ hw ω
  rw [judgeError, Real.sq_sqrt (div_nonneg hS hP)]
  rcases hP.lt_or_eq with h | h
  · field_simp
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ ↦ hw ω).1 h.symm
    rw [← h, zero_mul]
    exact (Finset.sum_eq_zero fun ω hω ↦ by rw [h0 ω hω, zero_mul]).symm

-- Where the error of the judge is `0`, the reward is the score on every outcome of positive weight.
private theorem eq_score_of_judgeError_eq_zero {ω : Ω} (hω : w ω ≠ 0)
    (h : judgeError w ans R j (ans ω) = 0) : R ω = j (ans ω) := by
  have h1 := answerWeight_mul_judgeError_sq hw ans R j (ans ω)
  rw [h, zero_pow two_ne_zero, mul_zero] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ ↦
    mul_nonneg (hw ω') (sq_nonneg (R ω' - j (ans ω)))).1 h1.symm ω (by simp)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h2).resolve_left hω))

-- The sum over the outcomes, grouped by answer.
private theorem sum_outcomes_eq_sum_answers [Fintype A] (p : A → ℝ) :
    ∑ ω, w ω * (1 / p (ans ω) - 1) * (R ω - j (ans ω)) ^ 2 =
      ∑ a, answerWeight w ans a * (1 / p a - 1) * judgeError w ans R j a ^ 2 := by
  rw [← Finset.sum_fiberwise univ ans]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h : ∑ ω with ans ω = a, w ω * (1 / p (ans ω) - 1) * (R ω - j (ans ω)) ^ 2 =
      (1 / p a - 1) * ∑ ω with ans ω = a, w ω * (R ω - j a) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    rw [(Finset.mem_filter.1 hω).2]
    ring
  rw [h, ← answerWeight_mul_judgeError_sq hw ans R j a]
  ring

end Answers

/-! ### The theorems -/

/-- **The estimate from the judge corrected on checked answers has the mean of the reward, and its
variance is that of the reward plus the mean of the squared errors of the judge weighted by
1/p − 1.** Let $\Omega$ be a finite set of outcomes with real weights $w(\omega)$, each outcome
$\omega$ having an answer $a(\omega)$ and a reward $R(\omega)$; let $j(a)$ be the score of a judge
and $p(a)$ a real number for each answer. When $w \ge 0$, $\sum_\omega w(\omega) = 1$ and
$0 \le p \le 1$, these are the law of an answer with its reward and the probabilities of checking
the answers; the identities below hold for all real weights. Assume that $p(a(\omega)) = 0$ only
if $w(\omega) = 0$ or $R(\omega) = j(a(\omega))$: an answer that is never checked is one on which
the judge makes no error. On $\Omega \times \{\text{checked}, \text{not checked}\}$ put the weights
$w(\omega) p(a(\omega))$ and $w(\omega)(1 - p(a(\omega)))$, and let
$Z = j(a) + (1/p(a))(R - j(a))$ if the answer is checked and $Z = j(a)$ otherwise, with $1/0 = 0$.
With $E X = \sum_x q(x) X(x)$ for the weights $q$ of the set on which $X$ is defined, and
$\mathrm{Var}\, X = E (X - E X)^2$:

1. $E Z = E R$;
2. $\mathrm{Var}\, Z = \mathrm{Var}\, R + \sum_\omega w(\omega)\,(1/p(a(\omega)) - 1)\,
   (R(\omega) - j(a(\omega)))^2$.

Source: derived here. Background: T. Zrnic and E. J. Candès, *Active Statistical Inference*,
International Conference on Machine Learning, 2024 (not read; unverified). -/
theorem checked_estimate_variance {Ω A : Type*} [Fintype Ω] (w : Ω → ℝ) (ans : Ω → A)
    (R : Ω → ℝ) (j p : A → ℝ) (hp : ∀ ω, w ω ≠ 0 → p (ans ω) = 0 → R ω = j (ans ω)) :
    expectation (checkedLaw w ans p) (checkedEstimate ans R j p) = expectation w R ∧
      variance (checkedLaw w ans p) (checkedEstimate ans R j p) =
        variance w R + ∑ ω, w ω * (1 / p (ans ω) - 1) * (R ω - j (ans ω)) ^ 2 := by
  have hE : expectation (checkedLaw w ans p) (checkedEstimate ans R j p) = expectation w R := by
    simp only [expectation, checkedLaw, checkedEstimate, Fintype.sum_prod_type, Fintype.sum_bool,
      Bool.false_eq_true, ↓reduceIte]
    exact Finset.sum_congr rfl fun ω _ ↦
      (sum_bool_check (w ω) (p (ans ω)) (j (ans ω)) (R ω) 0 (hp ω)).1
  refine ⟨hE, ?_⟩
  simp only [variance, hE]
  simp only [expectation, checkedLaw, checkedEstimate, Fintype.sum_prod_type, Fintype.sum_bool,
    ↓reduceIte, Bool.false_eq_true, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ ↦
    (sum_bool_check (w ω) (p (ans ω)) (j (ans ω)) (R ω) (∑ x, w x * R x) (hp ω)).2

/-- **The probabilities proportional to the error over the square root of the cost, capped at 1,
minimize ∑ P e²/p for their budget, and with unit costs the gain over checking every answer with
probability B is Var(e)/B.** Let $A$ be a finite set of answers with weights $P(a) \ge 0$ and errors
$e(a) \ge 0$ of the judge. Then, with $0 / 0 = 0$:

1. for costs $\kappa(a) > 0$ and $c > 0$, let $p^*(a) = \min(1, c\, e(a)/\sqrt{\kappa(a)})$; every
   $p$ with $0 \le p(a) \le 1$ for all $a$, with $p(a) = 0$ only if $e(a) = 0$, and with
   $\sum_a P(a) \kappa(a) p(a) \le \sum_a P(a) \kappa(a) p^*(a)$ satisfies
   $\sum_a P(a) e(a)^2 / p^*(a) \le \sum_a P(a) e(a)^2 / p(a)$;
2. for $B > 0$ with $\sum_a P(a) = 1$, $M = \sum_a P(a) e(a) > 0$ and $B e(a) \le M$ for all $a$,
   the probabilities $q(a) = B e(a) / M$ lie in $[0, 1]$ and satisfy $\sum_a P(a) q(a) = B$; every
   $p$ with $0 \le p(a) \le 1$ for all $a$, with $p(a) = 0$ only if $e(a) = 0$, and with
   $\sum_a P(a) p(a) \le B$ satisfies
   $\sum_a P(a) e(a)^2 / q(a) \le \sum_a P(a) e(a)^2 / p(a)$; $\sum_a P(a) e(a)^2 / q(a) = M^2 / B$;
   and $\sum_a P(a) e(a)^2 / B - \sum_a P(a) e(a)^2 / q(a) = \sum_a P(a) (e(a) - M)^2 / B$.

Source: derived here. Background: T. Zrnic and E. J. Candès, *Active Statistical Inference*,
International Conference on Machine Learning, 2024 (not read; unverified). -/
theorem check_probabilities_optimal {A : Type*} [Fintype A] (P e : A → ℝ) (hP : ∀ a, 0 ≤ P a)
    (he : ∀ a, 0 ≤ e a) :
    (∀ (κ : A → ℝ) (c : ℝ), (∀ a, 0 < κ a) → 0 < c → ∀ p : A → ℝ, (∀ a, 0 ≤ p a) →
      (∀ a, p a ≤ 1) → (∀ a, p a = 0 → e a = 0) →
      ∑ a, P a * κ a * p a ≤ ∑ a, P a * κ a * min 1 (c * e a / Real.sqrt (κ a)) →
      ∑ a, P a * (e a ^ 2 / min 1 (c * e a / Real.sqrt (κ a))) ≤ ∑ a, P a * (e a ^ 2 / p a)) ∧
    ∀ B : ℝ, 0 < B → ∑ a, P a = 1 → 0 < ∑ a, P a * e a → (∀ a, B * e a ≤ ∑ a, P a * e a) →
      (∀ a, 0 ≤ B * e a / ∑ a, P a * e a ∧ B * e a / ∑ a, P a * e a ≤ 1) ∧
      ∑ a, P a * (B * e a / ∑ a, P a * e a) = B ∧
      (∀ p : A → ℝ, (∀ a, 0 ≤ p a) → (∀ a, p a ≤ 1) → (∀ a, p a = 0 → e a = 0) →
        ∑ a, P a * p a ≤ B →
        ∑ a, P a * (e a ^ 2 / (B * e a / ∑ a, P a * e a)) ≤ ∑ a, P a * (e a ^ 2 / p a)) ∧
      ∑ a, P a * (e a ^ 2 / (B * e a / ∑ a, P a * e a)) = (∑ a, P a * e a) ^ 2 / B ∧
      ∑ a, P a * (e a ^ 2 / B) - ∑ a, P a * (e a ^ 2 / (B * e a / ∑ a, P a * e a)) =
        ∑ a, P a * (e a - ∑ a, P a * e a) ^ 2 / B := by
  refine ⟨fun κ c hκ hc p hp0 hp1 hpe hb ↦ optimal_aux P e κ hP he hκ hc p hp0 hp1 hpe hb,
    fun B hB hP1 hM hBe ↦ ?_⟩
  set M := ∑ a, P a * e a with hMdef
  have hq01 : ∀ a, 0 ≤ B * e a / M ∧ B * e a / M ≤ 1 := fun a ↦
    ⟨div_nonneg (mul_nonneg hB.le (he a)) hM.le, (div_le_one hM).2 (hBe a)⟩
  -- With unit costs and `c = B / M`, the probabilities `min(1, c e / √1)` are `B e / M`.
  have hmin : ∀ a, min 1 (B / M * e a / Real.sqrt 1) = B * e a / M := fun a ↦ by
    rw [Real.sqrt_one, div_one, div_mul_eq_mul_div]
    exact min_eq_right (hq01 a).2
  have hbudget : ∑ a, P a * (B * e a / M) = B := by
    have : ∑ a, P a * (B * e a / M) = B / M * M := by
      rw [hMdef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [this, div_mul_cancel₀ _ hM.ne']
  -- The value: each term is `P e M / B` (or `0` when `e = 0`).
  have hvalue : ∑ a, P a * (e a ^ 2 / (B * e a / M)) = M ^ 2 / B := by
    have hterm : ∀ a, P a * (e a ^ 2 / (B * e a / M)) = M / B * (P a * e a) := fun a ↦ by
      rcases (he a).lt_or_eq with h | h
      · field_simp
      · rw [← h]; simp
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.mul_sum, ← hMdef]
    ring
  refine ⟨hq01, hbudget, fun p hp0 hp1 hpe hb ↦ ?_, hvalue, ?_⟩
  · have h := optimal_aux P e (fun _ ↦ 1) hP he (fun _ ↦ one_pos) (div_pos hB hM) p hp0 hp1 hpe
      (by simp only [mul_one, hmin]; rw [hbudget]; exact hb)
    simp only [hmin] at h
    exact h
  · rw [hvalue]
    have e1 : ∑ a, P a * (e a ^ 2 / B) = (∑ a, P a * e a ^ 2) / B := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    have e2 : ∑ a, P a * (e a - M) ^ 2 / B = (∑ a, P a * e a ^ 2 - M ^ 2) / B := by
      rw [← Finset.sum_div]
      congr 1
      have : ∑ a, P a * (e a - M) ^ 2 =
          ∑ a, (P a * e a ^ 2 - 2 * M * (P a * e a) + M ^ 2 * P a) :=
        Finset.sum_congr rfl fun a _ ↦ by ring
      rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← hMdef, hP1]
      ring
    rw [e1, e2]
    ring

/-- **Checking each answer with probability proportional to the error of the judge over the square
root of the cost, capped at 1, minimizes the variance of the corrected estimate for its budget.**
Let $\Omega$ be a finite set of outcomes with weights $w(\omega) \ge 0$ (a law when their sum is
$1$), each outcome $\omega$ having an answer $a(\omega)$ in a finite set $A$ and a reward
$R(\omega)$, and let $j(a)$ be the score of a judge for each answer. Let
$P(a) = \sum_{\omega : a(\omega) = a} w(\omega)$ be the weight of the answer $a$ and $e(a) \ge 0$
the root mean square error of the judge on it,
$e(a)^2 = \bigl(\sum_{\omega : a(\omega) = a} w(\omega) (R(\omega) - j(a))^2\bigr) / P(a)$, with
$e(a) = 0$ if $P(a) = 0$. For $p : A \to \mathbb{R}$, put on
$\Omega \times \{\text{checked}, \text{not checked}\}$ the weights $w(\omega) p(a(\omega))$ and
$w(\omega)(1 - p(a(\omega)))$, and let $Z_p = j(a) + (1/p(a))(R - j(a))$ if the answer is checked
and $Z_p = j(a)$ otherwise, with $1/0 = 0$. With $E X = \sum_x q(x) X(x)$ for the weights $q$ of the
set on which $X$ is defined, and $\mathrm{Var}\, X = E (X - E X)^2$:

1. if $p(a) = 0$ only for answers with $e(a) = 0$, then $E Z_p = E R$ and
   $\mathrm{Var}\, Z_p = \mathrm{Var}\, R + \sum_a P(a)\,(1/p(a) - 1)\,e(a)^2$;
2. for costs $\kappa(a) > 0$ and $c > 0$, let $p^*(a) = \min(1, c\, e(a)/\sqrt{\kappa(a)})$; every
   $p$ with $0 \le p(a) \le 1$ for all $a$, with $p(a) = 0$ only if $e(a) = 0$, and with
   $\sum_a P(a) \kappa(a) p(a) \le \sum_a P(a) \kappa(a) p^*(a)$ satisfies
   $\mathrm{Var}\, Z_{p^*} \le \mathrm{Var}\, Z_p$.

Source: derived here. Background: T. Zrnic and E. J. Candès, *Active Statistical Inference*,
International Conference on Machine Learning, 2024 (not read; unverified). -/
theorem checked_estimate_variance_min {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (ans : Ω → A) (R : Ω → ℝ) (j : A → ℝ) :
    (∀ p : A → ℝ, (∀ a, p a = 0 → judgeError w ans R j a = 0) →
      expectation (checkedLaw w ans p) (checkedEstimate ans R j p) = expectation w R ∧
      variance (checkedLaw w ans p) (checkedEstimate ans R j p) = variance w R +
        ∑ a, answerWeight w ans a * (1 / p a - 1) * judgeError w ans R j a ^ 2) ∧
    ∀ (κ : A → ℝ) (c : ℝ), (∀ a, 0 < κ a) → 0 < c → ∀ p : A → ℝ, (∀ a, 0 ≤ p a) →
      (∀ a, p a ≤ 1) → (∀ a, p a = 0 → judgeError w ans R j a = 0) →
      ∑ a, answerWeight w ans a * κ a * p a ≤ ∑ a, answerWeight w ans a * κ a *
        min 1 (c * judgeError w ans R j a / Real.sqrt (κ a)) →
      variance (checkedLaw w ans fun a ↦ min 1 (c * judgeError w ans R j a / Real.sqrt (κ a)))
          (checkedEstimate ans R j fun a ↦ min 1 (c * judgeError w ans R j a / Real.sqrt (κ a))) ≤
        variance (checkedLaw w ans p) (checkedEstimate ans R j p) := by
  have h1 : ∀ p : A → ℝ, (∀ a, p a = 0 → judgeError w ans R j a = 0) →
      expectation (checkedLaw w ans p) (checkedEstimate ans R j p) = expectation w R ∧
      variance (checkedLaw w ans p) (checkedEstimate ans R j p) = variance w R +
        ∑ a, answerWeight w ans a * (1 / p a - 1) * judgeError w ans R j a ^ 2 := by
    intro p hp
    have h := checked_estimate_variance w ans R j p fun ω hω hpω ↦
      eq_score_of_judgeError_eq_zero hw ans R j hω (hp _ hpω)
    rw [sum_outcomes_eq_sum_answers hw ans R j p] at h
    exact h
  refine ⟨h1, fun κ c hκ hc p hp0 hp1 hpe hb ↦ ?_⟩
  have he : ∀ a, 0 ≤ judgeError w ans R j a := fun a ↦ Real.sqrt_nonneg _
  have hP : ∀ a, 0 ≤ answerWeight w ans a := fun a ↦ Finset.sum_nonneg fun ω _ ↦ hw ω
  have hstar : ∀ a, min 1 (c * judgeError w ans R j a / Real.sqrt (κ a)) = 0 →
      judgeError w ans R j a = 0 := fun a h ↦ by
    by_contra hne
    have : 0 < min 1 (c * judgeError w ans R j a / Real.sqrt (κ a)) :=
      lt_min one_pos (div_pos (mul_pos hc ((he a).lt_of_ne' hne)) (Real.sqrt_pos.2 (hκ a)))
    exact this.ne' h
  -- The part of the variance that depends on the probabilities.
  have hsum : ∀ p : A → ℝ,
      ∑ a, answerWeight w ans a * (1 / p a - 1) * judgeError w ans R j a ^ 2 =
        ∑ a, answerWeight w ans a * (judgeError w ans R j a ^ 2 / p a) -
          ∑ a, answerWeight w ans a * judgeError w ans R j a ^ 2 := fun p ↦ by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [(h1 _ hstar).2, (h1 p hpe).2, hsum, hsum]
  have := optimal_aux (answerWeight w ans) (judgeError w ans R j) κ hP he hκ hc p hp0 hp1 hpe hb
  linarith

end Cslib.MachineLearning.VerifiableRewards
