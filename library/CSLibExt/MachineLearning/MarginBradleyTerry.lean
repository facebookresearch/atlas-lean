/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Discriminative.LogisticRegression
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A margin in the Bradley–Terry loss makes the fitted preference overconfident

A reward model learns from pairs of answers $a$, $b$ labelled by annotators who prefer $a$ with
probability $q$, $0 < q < 1$. With the gap $\Delta$ between the rewards of $a$ and $b$, the
Bradley–Terry loss with a margin $m \ge 0$ charges $-\log \sigma(\Delta - m)$ when the label prefers
$a$ and $-\log \sigma(-\Delta - m)$ when it prefers $b$, where $\sigma$ is the logistic function;
its mean is $-q \log \sigma(\Delta - m) - (1 - q) \log \sigma(-\Delta - m)$. For every real $m$ this
expected loss has exactly one minimizing gap $\Delta^*$, and $x = e^{\Delta^*}$ is the positive root
of $(1 - q)x^2 + (1 - 2q)e^m x - q = 0$; for $m = 0$, $\sigma(\Delta^*) = q$. For $q > 1/2$ and
$m > 0$ the fitted preference is overconfident, $\sigma(\Delta^*) > q$, and
$\Delta^* > m + \log((2q - 1)/(1 - q))$, which grows without bound with $m$.

* `marginLoss`: the expected loss of the margin $m$ at the gap $\Delta$.
* `marginLoss_eq`: it equals $-q \log \sigma(\Delta - m) - (1 - q) \log \sigma(-\Delta - m)$.
* `isMin_marginLoss_iff`: for $0 < q < 1$ and every real $m$, a gap $\Delta$ minimizes the expected
  loss if and only if $x = e^\Delta$ satisfies $(1 - q)x^2 + (1 - 2q)e^m x - q = 0$.
* `existsUnique_isMin_marginLoss`: for $0 < q < 1$ and every real $m$, exactly one gap minimizes the
  expected loss.
* `sigmoid_of_isMin_marginLoss`: for $0 < q < 1$ and $m \ge 0$, the minimizing gap has
  $\sigma(\Delta^*) > q$ when $q > 1/2$ and $m > 0$, $\sigma(\Delta^*) < q$ when $q < 1/2$ and
  $m > 0$, and $\sigma(\Delta^*) = q$ if and only if $m = 0$ or $q = 1/2$.
* `lt_of_isMin_marginLoss`: for $1/2 < q < 1$, the minimizing gap satisfies
  $m + \log((2q - 1)/(1 - q)) < \Delta^*$ for every real $m$, so that it tends to infinity with $m$.

**Reading.** With the margin $m = 3$, a preference of $60\%$ for $a$ is fitted as more than $90\%$
(test).

## References

* H. Touvron et al., *Llama 2: Open Foundation and Fine-Tuned Chat Models*, preprint, 2023.
-/

@[expose] public section

namespace Cslib.MachineLearning.MarginBradleyTerry

open Real Cslib.MachineLearning.LogisticRegression

/-- **The expected loss of the margin $m$ at the gap $\Delta$.** For real numbers $q$, $m$ and
$\Delta$, the expected loss is $q$ times the log-loss of the score $\Delta - m$ on the label true
plus $1 - q$ times the log-loss of the score $\Delta + m$ on the label false. For $q$ in $(0, 1)$ it
is the expected loss when the label prefers $a$ with probability $q$; for other $q$ it is a weighted
sum.

Source: introduced here, as notation, for the Bradley–Terry loss with a margin of H. Touvron et al.,
*Llama 2: Open Foundation and Fine-Tuned Chat Models*, preprint, 2023, in substance. -/
noncomputable def marginLoss (q m Δ : ℝ) : ℝ :=
  q * logLoss true (Δ - m) + (1 - q) * logLoss false (Δ + m)

/-- **The expected loss is $-q \log \sigma(\Delta - m) - (1 - q) \log \sigma(-\Delta - m)$.** For
real numbers $q$, $m$ and $\Delta$, with $\sigma$ the logistic function, the expected loss of the
margin $m$ at the gap $\Delta$ is $-q \log \sigma(\Delta - m) - (1 - q) \log \sigma(-\Delta - m)$.

Source: derived here. -/
theorem marginLoss_eq (q m Δ : ℝ) :
    marginLoss q m Δ = -q * log (sigmoid (Δ - m)) - (1 - q) * log (sigmoid (-Δ - m)) := by
  have h1 : logLoss true (Δ - m) = -log (sigmoid (Δ - m)) := by
    rw [neg_log_sigmoid, softplus_neg]
    simp [logLoss, ind]
  have h2 : logLoss false (Δ + m) = -log (sigmoid (-Δ - m)) := by
    rw [neg_log_sigmoid, show -(-Δ - m) = Δ + m by ring]
    simp [logLoss, ind]
  rw [marginLoss, h1, h2]
  ring

-- the derivative of the expected loss
private theorem hasDerivAt_marginLoss (q m Δ : ℝ) :
    HasDerivAt (marginLoss q m) (q * (sigmoid (Δ - m) - 1) + (1 - q) * sigmoid (Δ + m)) Δ := by
  have h1 := (hasDerivAt_logLoss true (Δ - m)).comp Δ ((hasDerivAt_id Δ).sub_const m)
  have h2 := (hasDerivAt_logLoss false (Δ + m)).comp Δ ((hasDerivAt_id Δ).add_const m)
  have h := (h1.const_mul q).add (h2.const_mul (1 - q))
  convert h using 1
  · funext y; simp [marginLoss]
  · simp [ind]

-- the derivative is strictly increasing in the gap
private theorem strictMono_deriv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℝ) :
    StrictMono fun Δ => q * (sigmoid (Δ - m) - 1) + (1 - q) * sigmoid (Δ + m) := by
  intro a b hab
  have h1 := sigmoid_strictMono (show a - m < b - m by linarith)
  have h2 := sigmoid_strictMono (show a + m < b + m by linarith)
  simp only
  nlinarith

-- the derivative times a positive factor is the quadratic in `exp Δ`
private theorem deriv_mul_eq (q m Δ : ℝ) :
    (q * (sigmoid (Δ - m) - 1) + (1 - q) * sigmoid (Δ + m)) *
        ((exp Δ + exp m) * (exp Δ * exp m + 1)) =
      exp m * ((1 - q) * exp Δ ^ 2 + (1 - 2 * q) * exp m * exp Δ - q) := by
  have hx := exp_pos Δ
  have hc := exp_pos m
  have e1 : sigmoid (Δ - m) = exp Δ / (exp Δ + exp m) := by
    rw [sigmoid_def, neg_sub, exp_sub]
    field_simp
  have e2 : sigmoid (Δ + m) = exp Δ * exp m / (exp Δ * exp m + 1) := by
    rw [sigmoid_def, neg_add, exp_add, exp_neg, exp_neg]
    field_simp
  rw [e1, e2]
  field_simp
  ring

/-- **For $0 < q < 1$ and every real $m$, a gap $\Delta$ minimizes the expected loss if and only if
$x = e^\Delta$ satisfies $(1 - q)x^2 + (1 - 2q)e^m x - q = 0$.** Let $0 < q < 1$ and let $m$ and
$\Delta$ be real. Then the expected loss of the margin $m$ is smallest at $\Delta$ among all real
gaps if and only if $(1 - q)e^{2\Delta} + (1 - 2q)e^m e^\Delta - q = 0$.

Source: derived here. -/
theorem isMin_marginLoss_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m Δ : ℝ) :
    (∀ Δ', marginLoss q m Δ ≤ marginLoss q m Δ') ↔
      (1 - q) * exp Δ ^ 2 + (1 - 2 * q) * exp m * exp Δ - q = 0 := by
  set D := fun Δ => q * (sigmoid (Δ - m) - 1) + (1 - q) * sigmoid (Δ + m) with hD
  have hmono := strictMono_deriv hq0 hq1 m
  have hpos : 0 < (exp Δ + exp m) * (exp Δ * exp m + 1) := by positivity
  have key : D Δ = 0 ↔ (1 - q) * exp Δ ^ 2 + (1 - 2 * q) * exp m * exp Δ - q = 0 := by
    have := deriv_mul_eq q m Δ
    constructor
    · intro h
      have h' : exp m * ((1 - q) * exp Δ ^ 2 + (1 - 2 * q) * exp m * exp Δ - q) = 0 := by
        rw [← this]; simp only [hD] at h; rw [h, zero_mul]
      exact (mul_eq_zero.1 h').resolve_left (exp_pos m).ne'
    · intro h
      have h' : D Δ * ((exp Δ + exp m) * (exp Δ * exp m + 1)) = 0 := by
        simp only [hD]; rw [this, h, mul_zero]
      exact (mul_eq_zero.1 h').resolve_right hpos.ne'
  rw [← key]
  constructor
  · intro hmin
    exact (IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmin)
      (hasDerivAt_marginLoss q m Δ))
  · intro h0 Δ'
    have hcont : Continuous (marginLoss q m) :=
      continuous_iff_continuousAt.2 fun x => (hasDerivAt_marginLoss q m x).continuousAt
    rcases lt_trichotomy Δ Δ' with hlt | heq | hgt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (marginLoss q m) D hlt
        hcont.continuousOn fun x _ => hasDerivAt_marginLoss q m x
      have : 0 < D ξ := h0 ▸ hmono hξ.1
      rw [hslope, lt_div_iff₀ (by linarith)] at this
      linarith
    · rw [heq]
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (marginLoss q m) D hgt
        hcont.continuousOn fun x _ => hasDerivAt_marginLoss q m x
      have : D ξ < 0 := h0 ▸ hmono hξ.2
      rw [hslope, div_lt_iff₀ (by linarith)] at this
      linarith

/-- **For $0 < q < 1$ and every real $m$, exactly one gap minimizes the expected loss.** Let
$0 < q < 1$ and let $m$ be real. Then exactly one real gap $\Delta$ satisfies that the expected loss
of the margin $m$ at $\Delta$ is at most its value at every real gap.

Source: derived here. -/
theorem existsUnique_isMin_marginLoss {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℝ) :
    ∃! Δ, ∀ Δ', marginLoss q m Δ ≤ marginLoss q m Δ' := by
  have ha : 0 < 1 - q := by linarith
  set b := (1 - 2 * q) * exp m
  set d := b ^ 2 + 4 * (1 - q) * q
  have hd : 0 ≤ d := by positivity
  have hsd : |b| < √d := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg b) (by nlinarith)
  -- the positive root of the quadratic
  set x := (√d - b) / (2 * (1 - q))
  have hx : 0 < x := div_pos (by linarith [le_abs_self b]) (by linarith)
  have hroot : (1 - q) * x ^ 2 + b * x - q = 0 := by
    have hs : √d ^ 2 = ((1 - 2 * q) * exp m) ^ 2 + 4 * (1 - q) * q := sq_sqrt hd
    simp only [x, b]
    field_simp
    linear_combination hs
  refine ⟨log x, (isMin_marginLoss_iff hq0 hq1 m _).2 ?_, fun Δ hΔ => ?_⟩
  · rw [exp_log hx]; linear_combination hroot
  · have h1 := IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall hΔ)
      (hasDerivAt_marginLoss q m Δ)
    have h2 := IsLocalMin.hasDerivAt_eq_zero
      (Filter.Eventually.of_forall ((isMin_marginLoss_iff hq0 hq1 m (log x)).2
        (by rw [exp_log hx]; linear_combination hroot)))
      (hasDerivAt_marginLoss q m (log x))
    exact (strictMono_deriv hq0 hq1 m).injective (h1.trans h2.symm)

/-- **For $0 < q < 1$ and $m \ge 0$, the minimizing gap has $\sigma(\Delta^*) > q$ when $q > 1/2$
and $m > 0$, $\sigma(\Delta^*) < q$ when $q < 1/2$ and $m > 0$, and $\sigma(\Delta^*) = q$ if and
only if $m = 0$ or $q = 1/2$.** Let $0 < q < 1$, $m \ge 0$, and let $\Delta^*$ minimize the expected
loss of the margin $m$ over the real gaps. Then, with $\sigma$ the logistic function,
$\sigma(\Delta^*) > q$ if $q > 1/2$ and $m > 0$; $\sigma(\Delta^*) < q$ if $q < 1/2$ and $m > 0$;
and $\sigma(\Delta^*) = q$ if and only if $m = 0$ or $q = 1/2$.

Source: derived here. -/
theorem sigmoid_of_isMin_marginLoss {q m Δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hm : 0 ≤ m)
    (hΔ : ∀ Δ', marginLoss q m Δ ≤ marginLoss q m Δ') :
    (1 / 2 < q → 0 < m → q < sigmoid Δ) ∧ (q < 1 / 2 → 0 < m → sigmoid Δ < q) ∧
      (sigmoid Δ = q ↔ m = 0 ∨ q = 1 / 2) := by
  have hQ := (isMin_marginLoss_iff hq0 hq1 m Δ).1 hΔ
  set x := exp Δ with hxdef
  set c := exp m with hcdef
  have hx : 0 < x := exp_pos Δ
  have hc1 : 1 ≤ c := one_le_exp hm
  -- the sign of `(1 - q) x - q` is that of `(2 q - 1) (c - 1)`
  have hK : 0 < q + (1 - q) * x + (1 - 2 * q) * c := by
    have : x * ((1 - q) * x + (1 - 2 * q) * c) = q := by linear_combination hQ
    have : 0 < (1 - q) * x + (1 - 2 * q) * c := by
      by_contra h
      have h := not_lt.1 h
      nlinarith
    linarith
  have hPK : ((1 - q) * x - q) * (q + (1 - q) * x + (1 - 2 * q) * c) =
      q * (2 * q - 1) * (c - 1) := by linear_combination (1 - q) * hQ
  have hsig : sigmoid Δ - q = ((1 - q) * x - q) / (x + 1) := by
    rw [sigmoid_def, hxdef, exp_neg]
    field_simp
    ring
  have hx1 : 0 < x + 1 := by linarith
  refine ⟨fun hq hm' => ?_, fun hq hm' => ?_, ?_⟩
  · have hc : 1 < c := one_lt_exp_iff.2 hm'
    have : 0 < (1 - q) * x - q := by
      by_contra h; have h := not_lt.1 h
      nlinarith [mul_pos (mul_pos hq0 (show (0 : ℝ) < 2 * q - 1 by linarith))
        (show (0 : ℝ) < c - 1 by linarith)]
    have := div_pos this hx1
    linarith
  · have hc : 1 < c := one_lt_exp_iff.2 hm'
    have : (1 - q) * x - q < 0 := by
      by_contra h; have h := not_lt.1 h
      nlinarith [mul_pos (mul_pos hq0 (show (0 : ℝ) < 1 - 2 * q by linarith))
        (show (0 : ℝ) < c - 1 by linarith)]
    have := div_neg_of_neg_of_pos this hx1
    linarith
  · constructor
    · intro h
      have hP : (1 - q) * x - q = 0 := by
        have : ((1 - q) * x - q) / (x + 1) = 0 := by rw [← hsig, h, sub_self]
        rcases div_eq_zero_iff.1 this with h' | h'
        · exact h'
        · linarith
      rw [hP, zero_mul] at hPK
      rcases mul_eq_zero.1 hPK.symm with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · linarith
        · right; linarith
      · left
        have : exp m = 1 := by linarith
        exact exp_eq_one_iff m |>.1 this
    · intro h
      have hP : ((1 - q) * x - q) * (q + (1 - q) * x + (1 - 2 * q) * c) = 0 := by
        rw [hPK]
        rcases h with h | h
        · rw [hcdef, h, exp_zero]; ring
        · rw [h]; ring
      have hP' : (1 - q) * x - q = 0 := (mul_eq_zero.1 hP).resolve_right hK.ne'
      have : sigmoid Δ - q = 0 := by rw [hsig, hP', zero_div]
      linarith

/-- **For $1/2 < q < 1$, the minimizing gap satisfies $m + \log((2q - 1)/(1 - q)) < \Delta^*$ for
every real $m$, so that it tends to infinity with $m$.** Let $1/2 < q < 1$. For every real $m$ and
every gap $\Delta^*$ that minimizes the expected loss of the margin $m$,
$m + \log((2q - 1)/(1 - q)) < \Delta^*$. Hence for every real $M$ there is $m_0$ such that every
minimizing gap for a margin $m \ge m_0$ exceeds $M$.

Source: derived here. -/
theorem lt_of_isMin_marginLoss {q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) :
    (∀ m Δ, (∀ Δ', marginLoss q m Δ ≤ marginLoss q m Δ') → m + log ((2 * q - 1) / (1 - q)) < Δ) ∧
      ∀ M, ∃ m₀, ∀ m ≥ m₀, ∀ Δ, (∀ Δ', marginLoss q m Δ ≤ marginLoss q m Δ') → M < Δ := by
  have hq0 : 0 < q := by linarith
  have h2q : 0 < 2 * q - 1 := by linarith
  have ha : 0 < 1 - q := by linarith
  have bound : ∀ m Δ, (∀ Δ', marginLoss q m Δ ≤ marginLoss q m Δ') →
      m + log ((2 * q - 1) / (1 - q)) < Δ := by
    intro m Δ hΔ
    have hQ := (isMin_marginLoss_iff hq0 hq1 m Δ).1 hΔ
    have hx := exp_pos Δ
    have hc := exp_pos m
    have h1 : exp Δ * ((1 - q) * exp Δ + (1 - 2 * q) * exp m) = q := by linear_combination hQ
    have h2 : (2 * q - 1) * exp m < (1 - q) * exp Δ := by
      by_contra h; have h := not_lt.1 h
      nlinarith
    have h3 : (2 * q - 1) / (1 - q) * exp m < exp Δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ ha]; linarith
    have h4 := log_lt_log (by positivity) h3
    rwa [log_mul (by positivity) hc.ne', log_exp, log_exp, add_comm] at h4
  refine ⟨bound, fun M => ⟨M - log ((2 * q - 1) / (1 - q)), fun m hm Δ hΔ => ?_⟩⟩
  have := bound m Δ hΔ
  linarith

end Cslib.MachineLearning.MarginBradleyTerry
