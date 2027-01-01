/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.InformationTheory.Pinsker
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# Bayesian prediction of an opponent's play

Two players play a repeated game with finitely many actions. Player 1 follows a behavior strategy
$\tau$, a map from histories (lists of past action pairs, newest first) to laws of own actions. The
opponent follows one strategy $\sigma_{k^*}$ of a finite family $(\sigma_k)$, and player 1, not told
which, holds a prior $\mu$ on the family with $\mu(k^*) > 0$ (a grain of truth) and predicts the
opponent's next action by the posterior mixture $p(h) = \sum_k \mu(k \mid h)\,\sigma_k(h)$. Writing
$D(h) = \sum_b \sigma_{k^*}(h)(b) \ln(\sigma_{k^*}(h)(b) / p(h)(b))$ for the divergence of the
opponent's actual law from the prediction at a history $h$ reached with positive probability, and
$\mathbb E$ for expectations under the actual play:

* `likelihood`, `posterior`, `predictive`, `expectAfter`, `predictionDivergence`: the likelihood of
  the opponent's past actions along the history under each strategy, the posterior, the prediction,
  expectations after $t$ rounds of play, and $D$.
* `sum_expectAfter_predictionDivergence`: for every behavior strategy of player 1, every finite
  family of strategies of the opponent, every prior with $\mu(k^*) > 0$ and every horizon $T$,
  $\sum_{t < T} \mathbb E\, D(h_t) = \mathbb E \ln \mu(k^* \mid h_T) - \ln \mu(k^*)$, which is
  at most $\ln(1/\mu(k^*))$.
* `sum_expectAfter_tv_le`: under the same hypotheses, with $\delta(h)$ the total variation distance
  between $\sigma_{k^*}(h)$ and $p(h)$,
  $\sum_{t < T} \mathbb E\, \delta(h_t)^2 \le \ln(1/\mu(k^*))/2$, and for every
  $\varepsilon > 0$ the expected number of rounds $t < T$ with $\delta(h_t) > \varepsilon$ is at
  most $\ln(1/\mu(k^*))/(2\varepsilon^2)$.
* `sum_expectAfter_predictionDivergence_eq_iff`: under the same hypotheses,
  $\sum_{t < T} \mathbb E\, D(h_t) = \ln(1/\mu(k^*))$ exactly when
  $\mathbb E[1 - \mu(k^* \mid h_T)] = 0$: the posterior on the true index is $1$ almost surely after
  $T$ rounds.

**Reading.** Whatever player 1 does, a positive prior weight of the true index bounds the expected
number of rounds with an error above any fixed positive threshold in total variation, uniformly in
the horizon. The total expected divergence reaches its bound exactly when the posterior on the true
index is $1$ almost surely at the horizon.

## References

* E. Kalai and E. Lehrer, *Rational learning leads to Nash equilibrium*, Econometrica 61 (1993).
* D. Blackwell and L. Dubins, *Merging of opinions with increasing information*, Annals of
  Mathematical Statistics 33 (1962).
* M. Hutter, *Convergence and loss bounds for Bayesian sequence prediction*, IEEE Transactions on
  Information Theory 49 (2003).
-/

@[expose] public section

namespace MathlibExt.GameTheory.BayesianLearningOpponent

open Finset

variable {A B K : Type*}

/-- **Likelihood of the opponent's past actions.** For a strategy $\sigma_k$ of the opponent, the
product, over the rounds of the history $h$, of the probability that $\sigma_k$ gives the
opponent's action of that round after the history before it; $1$ for the empty history.

Source: in substance E. Kalai and E. Lehrer, *Rational learning leads to Nash equilibrium*,
Econometrica 61 (1993). -/
noncomputable def likelihood (σ : K → List (A × B) → PMF B) (k : K) : List (A × B) → ℝ
  | [] => 1
  | x :: h => likelihood σ k h * (σ k h x.2).toReal

-- The likelihood is nonnegative.
private theorem likelihood_nonneg (σ : K → List (A × B) → PMF B) (j : K) (h : List (A × B)) :
    0 ≤ likelihood σ j h := by
  induction h with
  | nil => simp [likelihood]
  | cons x h ih => exact mul_nonneg ih ENNReal.toReal_nonneg

variable [Fintype K]

/-- **Posterior on the opponent's strategy.** By Bayes' rule, after the history $h$ the posterior
weight of the index $k$ is $\mu(k) L_k(h) / \sum_j \mu(j) L_j(h)$, where $\mu$ is the prior and
$L_j$ the likelihood of the opponent's past actions; the number $0$ when the denominator is $0$.

Source: in substance E. Kalai and E. Lehrer, *Rational learning leads to Nash equilibrium*,
Econometrica 61 (1993). -/
noncomputable def posterior (μ : PMF K) (σ : K → List (A × B) → PMF B) (h : List (A × B))
    (k : K) : ℝ :=
  (μ k).toReal * likelihood σ k h / ∑ j, (μ j).toReal * likelihood σ j h

/-- **Prediction of the opponent's next action.** After a history $h$ to which some strategy of
positive prior probability gives a positive likelihood, player $1$ predicts the action $b$ with
probability $\sum_k \mu(k \mid h)\,\sigma_k(h)(b)$, the posterior mixture of the strategies; at any
other history the value is the number $0$.

Source: in substance E. Kalai and E. Lehrer, *Rational learning leads to Nash equilibrium*,
Econometrica 61 (1993). -/
noncomputable def predictive (μ : PMF K) (σ : K → List (A × B) → PMF B) (h : List (A × B))
    (b : B) : ℝ :=
  ∑ k, posterior μ σ h k * (σ k h b).toReal

section Bayes

variable (μ : PMF K) (σ : K → List (A × B) → PMF B) (k : K)

-- A history has positive weight under strategy `k` when its prior times likelihood is positive.
private theorem evidence_pos {h : List (A × B)} (hr : 0 < (μ k).toReal * likelihood σ k h) :
    0 < ∑ j, (μ j).toReal * likelihood σ j h :=
  hr.trans_le (single_le_sum (f := fun j => (μ j).toReal * likelihood σ j h)
    (fun j _ => mul_nonneg ENNReal.toReal_nonneg (likelihood_nonneg σ j h)) (mem_univ k))

-- The posterior lies in `[0, 1]`.
private theorem posterior_mem (h : List (A × B)) (j : K) :
    0 ≤ posterior μ σ h j ∧ posterior μ σ h j ≤ 1 := by
  have hn : ∀ i, 0 ≤ (μ i).toReal * likelihood σ i h := fun i =>
    mul_nonneg ENNReal.toReal_nonneg (likelihood_nonneg σ i h)
  refine ⟨div_nonneg (hn j) (sum_nonneg fun i _ => hn i), ?_⟩
  exact div_le_one_of_le₀ (single_le_sum (f := fun i => (μ i).toReal * likelihood σ i h)
    (fun i _ => hn i) (mem_univ j)) (sum_nonneg fun i _ => hn i)

-- The posteriors add up to one at a history of positive weight.
private theorem sum_posterior {h : List (A × B)} (hr : 0 < (μ k).toReal * likelihood σ k h) :
    ∑ j, posterior μ σ h j = 1 := by
  simp only [posterior]
  rw [← sum_div, div_self (evidence_pos μ σ k hr).ne']

-- The prediction is a probability vector at a history of positive weight.
private theorem predictive_nonneg (h : List (A × B)) (b : B) : 0 ≤ predictive μ σ h b :=
  sum_nonneg fun j _ => mul_nonneg (posterior_mem μ σ h j).1 ENNReal.toReal_nonneg

-- The prediction gives every action at least the posterior of `k` times its probability under `k`.
private theorem le_predictive (h : List (A × B)) (b : B) :
    posterior μ σ h k * (σ k h b).toReal ≤ predictive μ σ h b :=
  single_le_sum (f := fun j => posterior μ σ h j * (σ j h b).toReal)
    (fun j _ => mul_nonneg (posterior_mem μ σ h j).1 ENNReal.toReal_nonneg) (mem_univ k)

-- Bayes' rule for one round: the posterior of `k` is multiplied by the ratio of probabilities.
private theorem posterior_cons {h : List (A × B)} (hr : 0 < (μ k).toReal * likelihood σ k h)
    (a : A) {b : B} (hb : 0 < (σ k h b).toReal) :
    posterior μ σ ((a, b) :: h) k =
      posterior μ σ h k * ((σ k h b).toReal / predictive μ σ h b) := by
  have hZ := evidence_pos μ σ k hr
  have hpost : 0 < posterior μ σ h k := div_pos hr hZ
  have hp : 0 < predictive μ σ h b :=
    (mul_pos hpost hb).trans_le (le_predictive μ σ k h b)
  have hpred : ∑ j, (μ j).toReal * (likelihood σ j h * (σ j h b).toReal) =
      (∑ j, (μ j).toReal * likelihood σ j h) * predictive μ σ h b := by
    simp only [predictive, posterior, mul_sum]
    exact sum_congr rfl fun j _ => by field_simp
  have hpne : predictive μ σ h b ≠ 0 := hp.ne'
  simp only [posterior, likelihood]
  rw [hpred]
  field_simp

end Bayes

variable [Fintype B]

/-- **Divergence of the prediction.** At a history $h$ with $\mu(k \mid h) > 0$, the relative
entropy $\sum_b \sigma_k(h)(b) \ln(\sigma_k(h)(b) / p(h)(b))$ of the law of the opponent's action
under the strategy $k$ with respect to the prediction $p(h)$; at any other history the value of this
formula, with $x/0 = 0$ and $\ln 0 = 0$.

Source: in substance E. Kalai and E. Lehrer, *Rational learning leads to Nash equilibrium*,
Econometrica 61 (1993). -/
noncomputable def predictionDivergence (μ : PMF K) (σ : K → List (A × B) → PMF B) (k : K)
    (h : List (A × B)) : ℝ :=
  ∑ b, (σ k h b).toReal * Real.log ((σ k h b).toReal / predictive μ σ h b)

-- The prediction is a probability vector at a history of positive weight.
private theorem sum_predictive (μ : PMF K) (σ : K → List (A × B) → PMF B) (k : K)
    {h : List (A × B)} (hr : 0 < (μ k).toReal * likelihood σ k h) :
    ∑ b, predictive μ σ h b = 1 := by
  simp only [predictive]
  rw [sum_comm]
  simp only [← mul_sum, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, mul_one]
  exact sum_posterior μ σ k hr

variable [Fintype A]

/-- **Expectation after $t$ rounds of play.** For behavior strategies $\tau$ of player 1 and $\rho$
of the opponent, the expectation of a function $F$ of the history after $t$ further rounds of play
from the history $h$, each round drawing player 1's action from $\tau$ and the opponent's action
from $\rho$ independently.

Source: derived here. -/
noncomputable def expectAfter (τ : List (A × B) → PMF A) (ρ : List (A × B) → PMF B) :
    ℕ → List (A × B) → (List (A × B) → ℝ) → ℝ
  | 0, h, F => F h
  | t + 1, h, F => ∑ a, ∑ b, (τ h a).toReal * (ρ h b).toReal * expectAfter τ ρ t ((a, b) :: h) F

section Expectation

variable (τ : List (A × B) → PMF A) (ρ : List (A × B) → PMF B)

omit [Fintype B] [Fintype A] in
-- The weight of one round.
private theorem weight_nonneg (h : List (A × B)) (a : A) (b : B) :
    0 ≤ (τ h a).toReal * (ρ h b).toReal :=
  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

-- Expectations are linear.
private theorem expectAfter_add_smul (t : ℕ) (h : List (A × B)) (c : ℝ)
    (F G : List (A × B) → ℝ) :
    expectAfter τ ρ t h (fun x => c * F x + G x) =
      c * expectAfter τ ρ t h F + expectAfter τ ρ t h G := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [expectAfter, ih, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

-- Expectations are homogeneous.
private theorem expectAfter_smul (t : ℕ) (h : List (A × B)) (c : ℝ) (F : List (A × B) → ℝ) :
    expectAfter τ ρ t h (fun x => c * F x) = c * expectAfter τ ρ t h F := by
  have h1 := expectAfter_add_smul τ ρ t h c F (fun _ => 0)
  have h2 : expectAfter τ ρ t h (fun _ => 0) = 0 := by
    clear h1
    induction t generalizing h with
    | zero => rfl
    | succ t ih => simp [expectAfter, ih]
  simpa [h2] using h1

-- Expectations of constants.
private theorem expectAfter_const (t : ℕ) (h : List (A × B)) (c : ℝ) :
    expectAfter τ ρ t h (fun _ => c) = c := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [expectAfter, ih]
    simp only [mul_comm _ c, ← mul_sum, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one,
      mul_one]

end Expectation

section Reach

variable (τ : List (A × B) → PMF A) (μ : PMF K) (σ : K → List (A × B) → PMF B) (k : K)

-- One round of play adds the divergence of the prediction to the expected log-posterior.
private theorem sum_weight_log_posterior {h : List (A × B)}
    (hr : 0 < (μ k).toReal * likelihood σ k h) :
    ∑ a, ∑ b, (τ h a).toReal * (σ k h b).toReal * Real.log (posterior μ σ ((a, b) :: h) k) =
      Real.log (posterior μ σ h k) + predictionDivergence μ σ k h := by
  have hZ := evidence_pos μ σ k hr
  have hpost : 0 < posterior μ σ h k := div_pos hr hZ
  -- the round's term for the opponent's action `b`, whatever the own action
  have hterm : ∀ (a : A) (b : B), (σ k h b).toReal * Real.log (posterior μ σ ((a, b) :: h) k) =
      (σ k h b).toReal * Real.log (posterior μ σ h k) +
        (σ k h b).toReal * Real.log ((σ k h b).toReal / predictive μ σ h b) := by
    intro a b
    rcases (ENNReal.toReal_nonneg (a := σ k h b)).eq_or_lt with hb | hb
    · rw [← hb]; ring
    · have hp : 0 < predictive μ σ h b :=
        (mul_pos hpost hb).trans_le (le_predictive μ σ k h b)
      rw [posterior_cons μ σ k hr a hb, Real.log_mul hpost.ne' (div_pos hb hp).ne']
      ring
  have hsum : ∀ a : A, ∑ b, (σ k h b).toReal * Real.log (posterior μ σ ((a, b) :: h) k) =
      Real.log (posterior μ σ h k) + predictionDivergence μ σ k h := by
    intro a
    rw [sum_congr rfl fun b _ => hterm a b, sum_add_distrib, ← sum_mul,
      MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul, predictionDivergence]
  simp only [mul_assoc, ← mul_sum, hsum, ← sum_mul,
    MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]

-- From a history of positive weight, the expected log-posterior after `t + 1` rounds is the
-- expectation after `t` rounds of the log-posterior plus the divergence of the next round.
private theorem expectAfter_succ_log_posterior (t : ℕ) {h : List (A × B)}
    (hr : 0 < (μ k).toReal * likelihood σ k h) :
    expectAfter τ (σ k) (t + 1) h (fun x => Real.log (posterior μ σ x k)) =
      expectAfter τ (σ k) t h
        (fun x => 1 * Real.log (posterior μ σ x k) + predictionDivergence μ σ k x) := by
  induction t generalizing h with
  | zero =>
    simp only [expectAfter, one_mul]
    exact sum_weight_log_posterior τ μ σ k hr
  | succ t ih =>
    rw [expectAfter]
    conv_rhs => rw [expectAfter]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rcases (ENNReal.toReal_nonneg (a := σ k h b)).eq_or_lt with hb | hb
    · rw [← hb]; ring
    · have hr' : 0 < (μ k).toReal * likelihood σ k ((a, b) :: h) := by
        rw [likelihood, ← mul_assoc]; exact mul_pos hr hb
      rw [ih hr']

-- From a history of positive weight, the expected log-posterior after `T` rounds is the
-- log-posterior now plus the expected divergences of the `T` rounds.
private theorem expectAfter_log_posterior (T : ℕ) {h : List (A × B)}
    (hr : 0 < (μ k).toReal * likelihood σ k h) :
    expectAfter τ (σ k) T h (fun x => Real.log (posterior μ σ x k)) =
      Real.log (posterior μ σ h k) +
        ∑ t ∈ range T, expectAfter τ (σ k) t h (predictionDivergence μ σ k) := by
  induction T with
  | zero => simp [expectAfter]
  | succ T ih =>
    rw [expectAfter_succ_log_posterior τ μ σ k T hr, expectAfter_add_smul, one_mul, ih,
      sum_range_succ]
    ring

-- If `F` vanishes only where `G` does on histories of positive weight, and both are nonnegative,
-- a zero expectation of `F` gives a zero expectation of `G`.
omit [Fintype K] in
private theorem expectAfter_eq_zero_of {F G : List (A × B) → ℝ} (hF : ∀ x, 0 ≤ F x)
    (hFG : ∀ x, 0 < (μ k).toReal * likelihood σ k x → F x = 0 → G x = 0) (t : ℕ)
    {h : List (A × B)} (hr : 0 < (μ k).toReal * likelihood σ k h)
    (h0 : expectAfter τ (σ k) t h F = 0) : expectAfter τ (σ k) t h G = 0 := by
  have hnn : ∀ (H : List (A × B) → ℝ), (∀ x, 0 ≤ H x) → ∀ t h,
      0 ≤ expectAfter τ (σ k) t h H := by
    intro H hH t
    induction t with
    | zero => exact fun h => hH h
    | succ t ih =>
      intro h
      rw [expectAfter]
      exact sum_nonneg fun a _ => sum_nonneg fun b _ =>
        mul_nonneg (weight_nonneg τ (σ k) h a b) (ih _)
  induction t generalizing h with
  | zero => exact hFG h hr h0
  | succ t ih =>
    rw [expectAfter] at h0 ⊢
    have hterm := (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (weight_nonneg τ (σ k) h a b) (hnn F hF t _)).1 h0
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    have hab := (sum_eq_zero_iff_of_nonneg fun b _ =>
      mul_nonneg (weight_nonneg τ (σ k) h a b) (hnn F hF t _)).1 (hterm a (mem_univ a)) b
      (mem_univ b)
    rcases (ENNReal.toReal_nonneg (a := σ k h b)).eq_or_lt with hb | hb
    · rw [← hb]; ring
    · rcases (ENNReal.toReal_nonneg (a := τ h a)).eq_or_lt with ha | ha
      · rw [← ha]; ring
      · have hr' : 0 < (μ k).toReal * likelihood σ k ((a, b) :: h) := by
          rw [likelihood, ← mul_assoc]; exact mul_pos hr hb
        rw [ih hr' ((mul_eq_zero.1 hab).resolve_left (mul_pos ha hb).ne'), mul_zero]

-- If `F ≤ G` on histories of positive weight, the expectation of `F` is at most that of `G`.
omit [Fintype K] in
private theorem expectAfter_mono {F G : List (A × B) → ℝ}
    (hFG : ∀ x, 0 < (μ k).toReal * likelihood σ k x → F x ≤ G x) (t : ℕ)
    {h : List (A × B)} (hr : 0 < (μ k).toReal * likelihood σ k h) :
    expectAfter τ (σ k) t h F ≤ expectAfter τ (σ k) t h G := by
  induction t generalizing h with
  | zero => exact hFG h hr
  | succ t ih =>
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rcases (ENNReal.toReal_nonneg (a := σ k h b)).eq_or_lt with hb | hb
    · rw [← hb]; simp
    · have hr' : 0 < (μ k).toReal * likelihood σ k ((a, b) :: h) := by
        rw [likelihood, ← mul_assoc]; exact mul_pos hr hb
      exact mul_le_mul_of_nonneg_left (ih hr') (weight_nonneg τ (σ k) h a b)

end Reach

/-! ### Prediction errors -/

variable (τ : List (A × B) → PMF A) (μ : PMF K) (σ : K → List (A × B) → PMF B)

omit [Fintype B] [Fintype A] in
-- Before any play, the posterior is the prior.
private theorem posterior_nil (k : K) : posterior μ σ [] k = (μ k).toReal := by
  simp [posterior, likelihood, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one]

omit [Fintype B] [Fintype A] in
-- The log-posterior is nonpositive.
private theorem log_posterior_nonpos (h : List (A × B)) (k : K) :
    Real.log (posterior μ σ h k) ≤ 0 :=
  Real.log_nonpos (posterior_mem μ σ h k).1 (posterior_mem μ σ h k).2

/-- **When the true index has a positive prior weight $\mu(k)$, the expected divergences of the
predictions add up to the expected log-posterior gain.** In a
repeated game with finitely many actions, for every behavior strategy $\tau$ of player 1, every
finite family $(\sigma_j)$ of behavior strategies of the opponent, every prior $\mu$ on the family
and every horizon $T$, if the opponent plays $\sigma_k$ with $\mu(k) > 0$, then
$$\sum_{t < T} \mathbb E\, D(h_t) = \mathbb E \ln \mu(k \mid h_T) - \ln \mu(k) \le \ln(1/\mu(k)),$$
where $D(h)$ is the divergence of the prediction at $h$ and the expectations are under the actual
play.

Source: in substance, the bound on the cumulative relative entropy of a Bayesian mixture is in M.
Hutter, *Convergence and loss bounds for Bayesian sequence prediction*, IEEE Transactions on
Information Theory 49 (2003); the identity with the expected gain of the log-posterior is written
here for repeated play, and the proof is derived here. Related: E. Kalai and E. Lehrer, *Rational
learning leads to Nash equilibrium*, Econometrica 61 (1993), for learning with a grain of truth. -/
theorem sum_expectAfter_predictionDivergence {k : K} (hk : 0 < (μ k).toReal) (T : ℕ) :
    ∑ t ∈ range T, expectAfter τ (σ k) t [] (predictionDivergence μ σ k) =
        expectAfter τ (σ k) T [] (fun h => Real.log (posterior μ σ h k)) - Real.log (μ k).toReal ∧
      ∑ t ∈ range T, expectAfter τ (σ k) t [] (predictionDivergence μ σ k) ≤
        Real.log (1 / (μ k).toReal) := by
  have hr : 0 < (μ k).toReal * likelihood σ k [] := by simpa [likelihood] using hk
  have heq := expectAfter_log_posterior τ μ σ k T hr
  rw [posterior_nil] at heq
  have hid : ∑ t ∈ range T, expectAfter τ (σ k) t [] (predictionDivergence μ σ k) =
      expectAfter τ (σ k) T [] (fun h => Real.log (posterior μ σ h k)) -
        Real.log (μ k).toReal := by linarith
  refine ⟨hid, ?_⟩
  have hle : expectAfter τ (σ k) T [] (fun h => Real.log (posterior μ σ h k)) ≤ 0 := by
    have := expectAfter_mono τ μ σ k (F := fun h => Real.log (posterior μ σ h k))
      (G := fun _ => 0) (fun x _ => log_posterior_nonpos μ σ x k) T hr
    rwa [expectAfter_const] at this
  rw [hid, one_div, Real.log_inv]
  linarith

/-- **When the true index has a positive prior weight $\mu(k)$, the expected number of rounds with a
total variation error above $\varepsilon > 0$ is at most $\ln(1/\mu(k))/(2\varepsilon^2)$.** In a
repeated game with finitely many actions, for every behavior strategy of player 1, every finite
family of behavior strategies of the opponent, every prior $\mu$ and every horizon $T$, let the
opponent play the strategy $k$ with $\mu(k) > 0$, and let $\delta(h)$ be the total variation
distance between the law of the opponent's action and the prediction at $h$. Then
$\sum_{t < T} \mathbb E\, \delta(h_t)^2 \le \ln(1/\mu(k))/2$, and for every $\varepsilon > 0$ the
expected number of rounds $t < T$ with $\delta(h_t) > \varepsilon$ is at most
$\ln(1/\mu(k))/(2\varepsilon^2)$.

Source: in substance, the bound on the cumulative relative entropy of a Bayesian mixture is in M.
Hutter, *Convergence and loss bounds for Bayesian sequence prediction*, IEEE Transactions on
Information Theory 49 (2003); the bounds in total variation follow from it by the
Csiszár–Kullback–Pinsker inequality, and are written here for repeated play, with their proofs.
Related: E. Kalai and E. Lehrer, *Rational learning leads to Nash equilibrium*, Econometrica 61
(1993), for learning with a grain of truth. -/
theorem sum_expectAfter_tv_le {k : K} (hk : 0 < (μ k).toReal) (T : ℕ) :
    ∑ t ∈ range T, expectAfter τ (σ k) t []
        (fun h => (∑ b, |(σ k h b).toReal - predictive μ σ h b| / 2) ^ 2) ≤
        Real.log (1 / (μ k).toReal) / 2 ∧
      ∀ ε > 0, ∑ t ∈ range T, expectAfter τ (σ k) t []
        (fun h => if ε < ∑ b, |(σ k h b).toReal - predictive μ σ h b| / 2 then 1 else 0) ≤
        Real.log (1 / (μ k).toReal) / (2 * ε ^ 2) := by
  have hr : 0 < (μ k).toReal * likelihood σ k [] := by simpa [likelihood] using hk
  -- Pinsker's inequality at every history of positive weight
  have hpin : ∀ t, expectAfter τ (σ k) t []
      (fun h => (∑ b, |(σ k h b).toReal - predictive μ σ h b| / 2) ^ 2) ≤
      (1 / 2) * expectAfter τ (σ k) t [] (predictionDivergence μ σ k) := by
    intro t
    rw [← expectAfter_smul]
    refine expectAfter_mono τ μ σ k (fun x hx => ?_) t hr
    have hpost : 0 < posterior μ σ x k := div_pos hx (evidence_pos μ σ k hx)
    have hac : ∀ b, predictive μ σ x b = 0 → (σ k x b).toReal = 0 := by
      intro b hb
      have := le_predictive μ σ k x b
      rw [hb] at this
      exact le_antisymm (nonpos_of_mul_nonpos_right this hpost) ENNReal.toReal_nonneg
    have h := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_support
      (fun b => (σ k x b).toReal) (predictive μ σ x) (fun _ => ENNReal.toReal_nonneg)
      (predictive_nonneg μ σ x) (MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one _)
      (sum_predictive μ σ k hx) hac
    rw [← sum_div, div_pow]
    change _ ≤ 1 / 2 * predictionDivergence μ σ k x
    rw [predictionDivergence]
    linarith
  have hsum := (sum_expectAfter_predictionDivergence τ μ σ hk T).2
  have hTV : ∑ t ∈ range T, expectAfter τ (σ k) t []
      (fun h => (∑ b, |(σ k h b).toReal - predictive μ σ h b| / 2) ^ 2) ≤
      Real.log (1 / (μ k).toReal) / 2 := by
    calc _ ≤ ∑ t ∈ range T, (1 / 2) * expectAfter τ (σ k) t [] (predictionDivergence μ σ k) :=
          sum_le_sum fun t _ => hpin t
      _ ≤ _ := by rw [← mul_sum]; linarith
  refine ⟨hTV, fun ε hε => ?_⟩
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  -- the indicator of a large error is at most the squared error over `ε ^ 2`
  have hind : ∀ t, expectAfter τ (σ k) t []
      (fun h => if ε < ∑ b, |(σ k h b).toReal - predictive μ σ h b| / 2 then 1 else 0) ≤
      (1 / ε ^ 2) * expectAfter τ (σ k) t []
        (fun h => (∑ b, |(σ k h b).toReal - predictive μ σ h b| / 2) ^ 2) := by
    intro t
    rw [← expectAfter_smul]
    refine expectAfter_mono τ μ σ k (fun x _ => ?_) t hr
    split_ifs with hx
    · rw [one_div, le_inv_mul_iff₀ hε2, mul_one]
      exact pow_le_pow_left₀ hε.le hx.le 2
    · positivity
  calc _ ≤ ∑ t ∈ range T, (1 / ε ^ 2) * expectAfter τ (σ k) t []
        (fun h => (∑ b, |(σ k h b).toReal - predictive μ σ h b| / 2) ^ 2) :=
        sum_le_sum fun t _ => hind t
    _ ≤ (1 / ε ^ 2) * (Real.log (1 / (μ k).toReal) / 2) := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hTV (by positivity)
    _ = _ := by field_simp

/-- **When the true index has a positive prior weight $\mu(k)$, the sum of the expected divergences
reaches the bound $\ln(1/\mu(k))$ exactly when the posterior on the true index is $1$ almost
surely at the horizon.** In a repeated game with finitely
many actions, for every behavior strategy of player 1, every finite family of behavior strategies of
the opponent, every prior $\mu$ and every horizon $T$, let the opponent play the strategy $k$ with
$\mu(k) > 0$. Then the sum $\sum_{t < T} \mathbb E\, D(h_t)$ of the expected divergences of the
predictions equals $\ln(1/\mu(k))$ exactly when $\mathbb E[1 - \mu(k \mid h_T)] = 0$: after $T$
rounds the posterior gives the index $k$ probability $1$ at every history reached with positive
probability.

Source: derived here. -/
theorem sum_expectAfter_predictionDivergence_eq_iff {k : K} (hk : 0 < (μ k).toReal) (T : ℕ) :
    ∑ t ∈ range T, expectAfter τ (σ k) t [] (predictionDivergence μ σ k) =
        Real.log (1 / (μ k).toReal) ↔
      expectAfter τ (σ k) T [] (fun h => 1 - posterior μ σ h k) = 0 := by
  have hr : 0 < (μ k).toReal * likelihood σ k [] := by simpa [likelihood] using hk
  rw [(sum_expectAfter_predictionDivergence τ μ σ hk T).1, one_div, Real.log_inv]
  have hneg : expectAfter τ (σ k) T [] (fun h => -1 * Real.log (posterior μ σ h k)) =
      -1 * expectAfter τ (σ k) T [] (fun h => Real.log (posterior μ σ h k)) :=
    expectAfter_smul τ (σ k) T [] (-1) _
  have hpos : ∀ x, 0 < (μ k).toReal * likelihood σ k x → 0 < posterior μ σ x k :=
    fun x hx => div_pos hx (evidence_pos μ σ k hx)
  constructor
  · intro h
    have h0 : expectAfter τ (σ k) T [] (fun h => -1 * Real.log (posterior μ σ h k)) = 0 := by
      rw [hneg]; linarith
    refine expectAfter_eq_zero_of τ μ σ k
      (fun x => by have := log_posterior_nonpos μ σ x k; linarith)
      (fun x hx hF => ?_) T hr h0
    have hl : Real.log (posterior μ σ x k) = 0 := by linarith
    rcases Real.log_eq_zero.1 hl with h1 | h1 | h1
    · exact absurd h1 (hpos x hx).ne'
    · rw [h1, sub_self]
    · linarith [hpos x hx]
  · intro h
    have h0 := expectAfter_eq_zero_of τ μ σ k (F := fun h => 1 - posterior μ σ h k)
      (G := fun h => -1 * Real.log (posterior μ σ h k))
      (fun x => by have := (posterior_mem μ σ x k).2; linarith)
      (fun x _ hF => by
        have h1 : posterior μ σ x k = 1 := by linarith
        simp [h1]) T hr h
    rw [hneg] at h0
    linarith

end MathlibExt.GameTheory.BayesianLearningOpponent
