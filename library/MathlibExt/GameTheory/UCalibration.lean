/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BestReplyAlternative
public import MathlibExt.GameTheory.ProperScoring
public import MathlibExt.GameTheory.Regret
public import MathlibExt.InformationTheory.ChernoffInformation
public import MathlibExt.Probability.Statistics.BernoulliMLE
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UnitInterval

/-!
# U-calibration error

Kleinberg, Paes Leme, Schneider and Teng measure forecasts $p_1, \dots, p_T \in [0,1]$ of binary
outcomes $y_1, \dots, y_T$ by their worst regret over all bounded proper scoring rules, used as
losses: the U-calibration error. A forecaster's regret under a loss compares its total loss with
the least total loss of a fixed forecast, which by properness is the loss of the base rate, the
fraction of rounds in which the event happens. For a randomized forecaster the error is taken in
expectation. Through the scoring rules that best-responding agents induce, the U-calibration error
is also the largest regret of an agent with finitely many actions and utilities in $[-1, 1]$ who
best responds to every forecast.

## Main definitions

* `forecastReport`: the distribution on the outcomes that a forecast reports.
* `IsBoundedProperLoss`: scoring rules whose negative is proper (`ProperScoring.IsProper`) and
  whose losses at forecasts lie in `[-1, 1]`.
* `baseRate`: the fraction of rounds in which the event happens.
* `lossRegret`: the regret of forecasts under a loss, against the best fixed forecast.
* `uCalibrationError`: the U-calibration error.
* `expectedUCalibrationError`: its integral against a measure on forecast sequences.
* `IsBestResponse`: an agent's selection of a best response to every forecast, in the sense of
  `BestReplyAlternative.IsBestResponse`.

## Main statements

* `isLeast_sum_baseRate`: by properness, the least total loss of a fixed forecast is attained at
  the base rate.
* `uCalibrationError_eq_iSup_sub_baseRate`: the U-calibration error is the supremum of the
  regrets against the base-rate forecaster.
* `isGreatest_agentRegret_uCalibrationError`: it is the largest regret of a bounded
  best-responding agent, and some such agent attains it.

## Implementation notes

Outcomes are `Bool` (`true` when the event happens) and forecasts are points of `unitInterval`.
Scoring rules are `ProperScoring.ScoringRule Bool`, maps from reported distributions on `Bool`
and outcomes to reals; a forecast `p` reports the distribution `forecastReport p`, so only the
values of a rule at these reports enter. Scores are read as losses, so properness of a loss `S` is
`ProperScoring.IsProper Bool (fun q b => -S q b)`. An agent's regret is
`Regret.externalRegret` of its deterministic play `Pi.single (a (p t)) 1` against the losses
`-u`: the gap between the best fixed action's total utility and the agent's. The agent
characterization lets the agent choose among its best responses, and its actions are
`Fin (n + 1)`, any nonempty finite set. The supremum defining the U-calibration error is
attained (`exists_lossRegret_eq_uCalibrationError`): the regret of a loss depends only on its
values at the forecasts and the base rate, which range over a compact polytope.

## References

* [R. Kleinberg, R. Paes Leme, J. Schneider and Y. Teng, *U-Calibration: Forecasting for an
  Unknown Agent* (§2.1–§2.3, Lemma 3, §4.1, eq. (9))][kleinberg2023ucalibration]
-/

@[expose] public section

namespace MathlibExt.GameTheory.UCalibration

open MathlibExt.GameTheory.ProperScoring MathlibExt.GameTheory.Regret MeasureTheory
open scoped unitInterval

/-- **Report of a binary forecast.** For a forecast $p \in [0,1]$ of a binary event, the
probability distribution $q_p$ on the outcomes $\{\mathrm{false}, \mathrm{true}\}$ that gives the
outcome true (the event happens) probability $p$ and the outcome false probability $1 - p$: the
Bernoulli mass vector of $p$ (`MathlibExt.InformationTheory.bernoulliMass`).

Source: [R. Kleinberg, R. Paes Leme, J. Schneider and Y. Teng, *U-Calibration: Forecasting for
an Unknown Agent* (§2.1, p. 4)][kleinberg2023ucalibration]. -/
noncomputable def forecastReport (p : I) : Bool → ℝ :=
  MathlibExt.InformationTheory.bernoulliMass p

-- The report of a forecast, written out.
theorem forecastReport_eq (p : I) : forecastReport p = fun b => if b then (p : ℝ) else 1 - p :=
  rfl

/-- **Bounded proper losses for binary forecasts.** A scoring rule $S$ on the outcomes
$\{\mathrm{false}, \mathrm{true}\}$, which scores a reported distribution $q$ and an outcome $b$
by $S(q, b)$, read as a loss, is a bounded proper loss when

- its negative $-S$ is proper: for all probability distributions $w$ (the belief) and $q$ (the
  report) on the outcomes, $\sum_b w(b)\, S(w, b) \le \sum_b w(b)\, S(q, b)$, so that reporting
  the belief minimizes the expected loss; and
- $-1 \le S(q_p, b) \le 1$ for every forecast $p \in [0,1]$ and every outcome $b$, where $q_p$ is
  the distribution that gives the outcome true probability $p$ and false probability $1 - p$.

Source: introduced here, for the bounded proper scoring rules of
[R. Kleinberg, R. Paes Leme, J. Schneider and Y. Teng, *U-Calibration: Forecasting for an
Unknown Agent* (§2.1, pp. 4–5, and §4.1, p. 10)][kleinberg2023ucalibration], which are defined
there as penalties $\ell(p, b) \in [-1, 1]$ of forecasts $p \in [0,1]$ and outcomes
$b \in \{0, 1\}$. -/
def IsBoundedProperLoss (S : ScoringRule Bool) : Prop :=
  IsProper Bool (fun q b => -S q b) ∧
    ∀ (p : I) (b : Bool), -1 ≤ S (forecastReport p) b ∧ S (forecastReport p) b ≤ 1

/-- **Base rate of binary outcomes.** For outcomes $y_1, \dots, y_T \in \{\mathrm{false},
\mathrm{true}\}$, the point $\frac1T\, \#\{t : y_t = \mathrm{true}\}$ of $[0,1]$, the fraction of
rounds in which the event happens; for $T = 0$ it is $0$. It is the sample proportion of the
outcomes, with true counted as a success
(`MathlibExt.Probability.Statistics.BernoulliMLE.sampleProportionParam`).

Source: [R. Kleinberg, R. Paes Leme, J. Schneider and Y. Teng, *U-Calibration: Forecasting for
an Unknown Agent* (§2.2, p. 5)][kleinberg2023ucalibration]. -/
noncomputable def baseRate {T : ℕ} (y : Fin T → Bool) : I :=
  MathlibExt.Probability.Statistics.BernoulliMLE.sampleProportionParam y

/-- **Regret of binary forecasts under a loss.** For forecasts $p_1, \dots, p_T \in [0,1]$ of
outcomes $y_1, \dots, y_T \in \{\mathrm{false}, \mathrm{true}\}$ and a scoring rule $S$ on the
outcomes read as a loss, the regret is

$$\sum_{t=1}^T S(q_{p_t}, y_t) - \inf_{p \in [0,1]} \sum_{t=1}^T S(q_p, y_t),$$

the total loss of the forecasts minus the least total loss of a fixed forecast, where $q_p$ is the
distribution that gives the outcome true probability $p$ and false probability $1 - p$. The
infimum is a real infimum, which is $0$ when the totals are not bounded below.

Source: introduced here, for the scoring rule regret of
[R. Kleinberg, R. Paes Leme, J. Schneider and Y. Teng, *U-Calibration: Forecasting for an
Unknown Agent* (§2.2, eq. (5), p. 6)][kleinberg2023ucalibration], which subtracts there the
total loss of the forecaster that always forecasts the base rate. -/
noncomputable def lossRegret {T : ℕ} (S : ScoringRule Bool) (p : Fin T → I) (y : Fin T → Bool) :
    ℝ :=
  ∑ t, S (forecastReport (p t)) (y t) - ⨅ q : I, ∑ t, S (forecastReport q) (y t)

/-- **U-calibration error.** For forecasts $p_1, \dots, p_T \in [0,1]$ of outcomes
$y_1, \dots, y_T \in \{\mathrm{false}, \mathrm{true}\}$, the U-calibration error is

$$\mathrm{UCal}_T = \sup_S \Big( \sum_{t=1}^T S(q_{p_t}, y_t) - \inf_{p \in [0,1]} \sum_{t=1}^T
S(q_p, y_t) \Big),$$

the supremum, over all bounded proper losses $S$, of the regret of the forecasts against the best
fixed forecast. Here a bounded proper loss is a scoring rule $S$ on the outcomes, scoring a
reported distribution $q$ and an outcome $b$ by $S(q, b)$, such that
$\sum_b w(b)\, S(w, b) \le \sum_b w(b)\, S(q, b)$ for all probability distributions $w$ and $q$
on the outcomes and $-1 \le S(q_p, b) \le 1$ for all $p \in [0,1]$ and outcomes $b$, where $q_p$
gives the outcome true probability $p$ and false probability $1 - p$.

Source: introduced here, for the U-calibration error of
[R. Kleinberg, R. Paes Leme, J. Schneider and Y. Teng, *U-Calibration: Forecasting for an
Unknown Agent* (§4.1, eq. (9), p. 10)][kleinberg2023ucalibration], whose regrets subtract the
total loss of the forecaster that always forecasts the base rate. -/
noncomputable def uCalibrationError {T : ℕ} (p : Fin T → I) (y : Fin T → Bool) : ℝ :=
  ⨆ S : {S : ScoringRule Bool // IsBoundedProperLoss S}, lossRegret S.1 p y

/-- **Expected U-calibration error of a randomized forecaster.** For outcomes
$y_1, \dots, y_T \in \{\mathrm{false}, \mathrm{true}\}$ and a measure $\mu$ on sequences of
forecasts $(p_1, \dots, p_T) \in [0,1]^T$, such as the law of the forecasts of a randomized
forecaster against these outcomes, the expected U-calibration error is the integral
$\int \mathrm{UCal}_T(p, y)\, d\mu(p)$ of the U-calibration error of the forecasts $p$: the
supremum, over all scoring rules $S$ on the outcomes such that
$\sum_b w(b)\, S(w, b) \le \sum_b w(b)\, S(q, b)$ for all probability distributions $w$ and $q$
on the outcomes and $-1 \le S(q_r, b) \le 1$ for all $r \in [0,1]$ and outcomes $b$, of
$\sum_t S(q_{p_t}, y_t) - \inf_{r \in [0,1]} \sum_t S(q_r, y_t)$, where $q_r$ gives the outcome
true probability $r$ and false probability $1 - r$. The integral is a Bochner integral, which is
$0$ when the integrand is not integrable.

Source: introduced here, for the expected U-calibration error of randomized forecasters in
[R. Kleinberg, R. Paes Leme, J. Schneider and Y. Teng, *U-Calibration: Forecasting for an
Unknown Agent* (§1, p. 3, and §2.2, p. 5)][kleinberg2023ucalibration], where the forecasts are
drawn by a randomized algorithm against outcomes fixed in advance. -/
noncomputable def expectedUCalibrationError {T : ℕ} (μ : Measure (Fin T → I))
    (y : Fin T → Bool) : ℝ :=
  ∫ p, uCalibrationError p y ∂μ

/-- **Best responses of an agent to binary forecasts.** For a set $A$ of actions with utilities
$u(a, b)$ for action $a$ and outcome $b \in \{\mathrm{false}, \mathrm{true}\}$, a selection
$a^* : [0,1] \to A$ plays a best response to every forecast when, for every forecast
$p \in [0,1]$, the action $a^*(p)$ is a best response to the belief that gives the outcome true
probability $p$ and false probability $1 - p$: for every action $a$,
$(1 - p)\, u(a, \mathrm{false}) + p\, u(a, \mathrm{true}) \le
(1 - p)\, u(a^*(p), \mathrm{false}) + p\, u(a^*(p), \mathrm{true})$, so that $a^*(p)$
maximizes the expected utility when the event happens with probability $p$.

Source: [R. Kleinberg, R. Paes Leme, J. Schneider and Y. Teng, *U-Calibration: Forecasting for
an Unknown Agent* (§2.2, p. 5, and §2.3, p. 7)][kleinberg2023ucalibration]. -/
def IsBestResponse {A : Type*} (u : A → Bool → ℝ) (a : I → A) : Prop :=
  ∀ p : I, BestReplyAlternative.IsBestResponse u
    (Convexity.StdSimplex.ofWeights (forecastReport p)
      (fun b => by cases b <;> simp [forecastReport_eq, p.2.1, p.2.2])
      (by simp [forecastReport_eq])) (a p)

-- A best response to every forecast, written out.
theorem isBestResponse_iff {A : Type*} (u : A → Bool → ℝ) (a : I → A) :
    IsBestResponse u a ↔ ∀ (p : I) (b : A), (1 - (p : ℝ)) * u b false + p * u b true ≤
      (1 - (p : ℝ)) * u (a p) false + p * u (a p) true := by
  simp only [IsBestResponse, BestReplyAlternative.IsBestResponse,
    BestReplyAlternative.expectedPayoff, Convexity.StdSimplex.ofWeights_weights,
    Fintype.sum_bool, forecastReport_eq, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h p b
    linarith [h p b]
  · intro h p b
    linarith [h p b]

-- The report of a forecast is a probability distribution on the outcomes.
theorem isSimplex_forecastReport (p : I) : IsSimplex (forecastReport p) := by
  rw [isSimplex_iff]
  refine ⟨fun b => ?_, ?_⟩
  · cases b
    · simpa [forecastReport_eq] using unitInterval.le_one p
    · simpa [forecastReport_eq] using unitInterval.nonneg p
  · simp [forecastReport_eq]

-- Every probability distribution on the outcomes is the report of a forecast.
theorem exists_forecastReport_eq {w : Bool → ℝ} (hw : IsSimplex w) :
    ∃ r : I, forecastReport r = w := by
  obtain ⟨h0, h1⟩ := (isSimplex_iff w).1 hw
  have hsum : w false + w true = 1 := by simpa [add_comm] using h1
  refine ⟨⟨w true, h0 true, by linarith [h0 false]⟩, funext fun b => ?_⟩
  cases b
  · simp only [forecastReport_eq, Bool.false_eq_true, ↓reduceIte]
    linarith
  · simp [forecastReport_eq]

-- A total over the rounds is the horizon times the expectation at the base rate.
theorem sum_comp_eq {T : ℕ} (y : Fin T → Bool) (f : Bool → ℝ) :
    ∑ t, f (y t) = T * ((1 - (baseRate y : ℝ)) * f false + baseRate y * f true) := by
  set n : ℕ := (Finset.univ.filter fun t => y t = true).card with hn
  have hind : ∀ t, f (y t) = (if y t = true then (1 : ℝ) else 0) * f true +
      (1 - if y t = true then (1 : ℝ) else 0) * f false := by
    intro t
    cases y t <;> simp
  have hcount : ∑ t, (if y t = true then (1 : ℝ) else 0) = n := by
    rw [Finset.sum_boole]
  have hsplit : ∑ t, f (y t) = n * f true + (T - n) * f false := by
    rw [Finset.sum_congr rfl fun t _ => hind t, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, Finset.sum_sub_distrib, hcount]
    simp
  rw [hsplit]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have : n = 0 := by simp [hn]
    simp [this]
  · have hT' : (T : ℝ) ≠ 0 := by positivity
    simp only [baseRate, MathlibExt.Probability.Statistics.BernoulliMLE.sampleProportionParam,
      MathlibExt.Probability.Statistics.BernoulliMLE.sampleProportion, ← hn]
    field_simp
    ring

-- The expected score at a forecast's report, as a mixture of the two outcomes.
theorem expectedScore_forecastReport (S : ScoringRule Bool) (w : I) (q : Bool → ℝ) :
    expectedScore Bool S (forecastReport w) q = (1 - (w : ℝ)) * S q false + w * S q true := by
  simp [expectedScore, forecastReport_eq, add_comm]

-- Properness of a loss, at the reports of forecasts.
theorem self_le_of_isProper_neg {S : ScoringRule Bool} (hS : IsProper Bool fun q b => -S q b)
    (w r : I) :
    (1 - (w : ℝ)) * S (forecastReport w) false + w * S (forecastReport w) true ≤
      (1 - (w : ℝ)) * S (forecastReport r) false + w * S (forecastReport r) true := by
  have h := hS (forecastReport w) (forecastReport r) (isSimplex_forecastReport w)
    (isSimplex_forecastReport r)
  rw [expectedScore_forecastReport, expectedScore_forecastReport] at h
  linarith

/-- **The best fixed forecast is the base rate.** Let $S$ be a scoring rule on the outcomes
$\{\mathrm{false}, \mathrm{true}\}$, scoring a reported distribution $q$ and an outcome $b$ by
$S(q, b)$, whose negative is proper: $\sum_b w(b)\, S(w, b) \le \sum_b w(b)\, S(q, b)$ for all
probability distributions $w$ and $q$ on the outcomes. For outcomes
$y_1, \dots, y_T \in \{\mathrm{false}, \mathrm{true}\}$ with base rate
$\beta = \frac1T\, \#\{t : y_t = \mathrm{true}\}$ ($\beta = 0$ for $T = 0$), the least total loss
$\sum_{t=1}^T S(q_p, y_t)$ of a fixed forecast $p \in [0,1]$ exists and is attained at $p = \beta$,
where $q_p$ is the distribution that gives the outcome true probability $p$ and false probability
$1 - p$.

Source: [R. Kleinberg, R. Paes Leme, J. Schneider and Y. Teng, *U-Calibration: Forecasting for
an Unknown Agent* (§2.2, footnote 4, p. 5, and §3.2, proof of Theorem 6,
p. 9)][kleinberg2023ucalibration], where it is used for bounded proper scoring rules, penalties
$\ell(p, b) \in [-1, 1]$ of forecasts $p \in [0,1]$ and outcomes $b \in \{0, 1\}$. -/
theorem isLeast_sum_baseRate {T : ℕ} {S : ScoringRule Bool}
    (hS : IsProper Bool fun q b => -S q b) (y : Fin T → Bool) :
    IsLeast (Set.range fun r : I => ∑ t, S (forecastReport r) (y t))
      (∑ t, S (forecastReport (baseRate y)) (y t)) := by
  refine ⟨⟨baseRate y, rfl⟩, ?_⟩
  rintro _ ⟨r, rfl⟩
  simp only
  rw [sum_comp_eq y (S (forecastReport (baseRate y))), sum_comp_eq y (S (forecastReport r))]
  exact mul_le_mul_of_nonneg_left (self_le_of_isProper_neg hS (baseRate y) r) (Nat.cast_nonneg T)

-- The regret is the source's regret against the base-rate forecaster.
theorem lossRegret_eq_sub_baseRate {T : ℕ} {S : ScoringRule Bool}
    (hS : IsProper Bool fun q b => -S q b) (p : Fin T → I) (y : Fin T → Bool) :
    lossRegret S p y =
      ∑ t, S (forecastReport (p t)) (y t) - ∑ t, S (forecastReport (baseRate y)) (y t) := by
  rw [lossRegret, iInf, (isLeast_sum_baseRate hS y).csInf_eq]

-- The zero rule is a bounded proper loss.
theorem isBoundedProperLoss_zero : IsBoundedProperLoss (fun _ _ => 0) := by
  refine ⟨fun w q _ _ => by simp [expectedScore], fun _ _ => ⟨by norm_num, by norm_num⟩⟩

-- The regrets under bounded proper losses are at most twice the horizon.
theorem lossRegret_le {T : ℕ} {S : ScoringRule Bool} (hS : IsBoundedProperLoss S)
    (p : Fin T → I) (y : Fin T → Bool) : lossRegret S p y ≤ 2 * T := by
  rw [lossRegret_eq_sub_baseRate hS.1]
  have h1 : ∑ t, S (forecastReport (p t)) (y t) ≤ ∑ _t : Fin T, (1 : ℝ) :=
    Finset.sum_le_sum fun t _ => (hS.2 (p t) (y t)).2
  have h2 : ∑ _t : Fin T, (-1 : ℝ) ≤ ∑ t, S (forecastReport (baseRate y)) (y t) :=
    Finset.sum_le_sum fun t _ => (hS.2 (baseRate y) (y t)).1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    mul_neg] at h1 h2
  linarith

-- The regrets under bounded proper losses are bounded above.
theorem bddAbove_range_lossRegret {T : ℕ} (p : Fin T → I) (y : Fin T → Bool) :
    BddAbove (Set.range fun S : {S : ScoringRule Bool // IsBoundedProperLoss S} =>
      lossRegret S.1 p y) :=
  ⟨2 * T, by rintro _ ⟨S, rfl⟩; exact lossRegret_le S.2 p y⟩

/-- **U-calibration error against the base-rate forecaster.** For forecasts
$p_1, \dots, p_T \in [0,1]$ of outcomes $y_1, \dots, y_T \in \{\mathrm{false}, \mathrm{true}\}$
with base rate $\beta = \frac1T\, \#\{t : y_t = \mathrm{true}\}$ ($\beta = 0$ for $T = 0$), the
U-calibration error is

$$\mathrm{UCal}_T = \sup_S \Big( \sum_{t=1}^T S(q_{p_t}, y_t) - \sum_{t=1}^T S(q_\beta, y_t)
\Big),$$

the supremum, over the scoring rules $S$ on the outcomes such that
$\sum_b w(b)\, S(w, b) \le \sum_b w(b)\, S(q, b)$ for all probability distributions $w$ and $q$
on the outcomes and $-1 \le S(q_r, b) \le 1$ for all $r \in [0,1]$ and outcomes $b$, of the
regret against the forecaster that always forecasts $\beta$; here $q_r$ gives the outcome true
probability $r$ and false probability $1 - r$.

Source: [R. Kleinberg, R. Paes Leme, J. Schneider and Y. Teng, *U-Calibration: Forecasting for
an Unknown Agent* (§2.2, eq. (5), p. 6, and §4.1, eq. (9), p. 10)][kleinberg2023ucalibration]. -/
theorem uCalibrationError_eq_iSup_sub_baseRate {T : ℕ} (p : Fin T → I) (y : Fin T → Bool) :
    uCalibrationError p y = ⨆ S : {S : ScoringRule Bool // IsBoundedProperLoss S},
      (∑ t, S.1 (forecastReport (p t)) (y t) - ∑ t, S.1 (forecastReport (baseRate y)) (y t)) :=
  iSup_congr fun S => lossRegret_eq_sub_baseRate S.2.1 p y

-- An agent's regret, written out.
theorem externalRegret_single {T n : ℕ} (u : Fin (n + 1) → Bool → ℝ) (a : I → Fin (n + 1))
    (p : Fin T → I) (y : Fin T → Bool) :
    externalRegret (fun t => Pi.single (a (p t)) 1) (fun t b => -u b (y t)) =
      -∑ t, u (a (p t)) (y t) -
        Finset.univ.inf' Finset.univ_nonempty fun b => -∑ t, u b (y t) := by
  have h1 : expectedLoss (fun t => Pi.single (a (p t)) 1) (fun t b => -u b (y t)) =
      -∑ t, u (a (p t)) (y t) := by
    simp [expectedLoss, Pi.single_apply]
  have h2 : cumulativeLoss (fun t b => -u b (y t)) = fun b => -∑ t, u b (y t) := by
    funext b
    simp [cumulativeLoss]
  rw [externalRegret, h1, h2]

-- An agent's regret is the regret of the loss its best responses induce.
theorem exists_lossRegret_eq_agentRegret {T n : ℕ} (u : Fin (n + 1) → Bool → ℝ)
    (a : I → Fin (n + 1)) (hu : ∀ b x, |u b x| ≤ 1) (ha : IsBestResponse u a)
    (p : Fin T → I) (y : Fin T → Bool) :
    ∃ S, IsBoundedProperLoss S ∧
      lossRegret S p y =
        externalRegret (fun t => Pi.single (a (p t)) 1) (fun t b => -u b (y t)) := by
  rw [isBestResponse_iff] at ha
  -- The loss of a report is minus the utility of the best response to its forecast.
  set S : ScoringRule Bool := fun q b => -u (a (Set.projIcc 0 1 zero_le_one (q true))) b with hSdef
  have hSf : ∀ (r : I) (b : Bool), S (forecastReport r) b = -u (a r) b := by
    intro r b
    simp [hSdef, forecastReport_eq, Set.projIcc_val]
  have hproper : IsProper Bool fun q b => -S q b := by
    intro w q hw hq
    obtain ⟨r, rfl⟩ := exists_forecastReport_eq hw
    obtain ⟨s, rfl⟩ := exists_forecastReport_eq hq
    rw [expectedScore_forecastReport, expectedScore_forecastReport]
    simp only [hSf, neg_neg]
    exact ha r (a s)
  have hS : IsBoundedProperLoss S := ⟨hproper, fun r b => by
    rw [hSf]
    exact ⟨by linarith [(abs_le.1 (hu (a r) b)).2], by linarith [(abs_le.1 (hu (a r) b)).1]⟩⟩
  refine ⟨S, hS, ?_⟩
  rw [lossRegret_eq_sub_baseRate hproper, externalRegret_single]
  simp only [hSf, Finset.sum_neg_distrib]
  -- The best fixed action earns what the best response to the base rate earns.
  have hmin : Finset.univ.inf' Finset.univ_nonempty (fun b => -∑ t, u b (y t)) =
      -∑ t, u (a (baseRate y)) (y t) := by
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ (a (baseRate y))))
      (Finset.le_inf' _ _ fun b _ => ?_)
    rw [neg_le_neg_iff, sum_comp_eq y (u b), sum_comp_eq y (u (a (baseRate y)))]
    exact mul_le_mul_of_nonneg_left (ha (baseRate y) b) (Nat.cast_nonneg T)
  rw [hmin]

-- The regret of a bounded proper loss is the regret of an agent that best responds.
theorem exists_agentRegret_eq_lossRegret {T : ℕ} {S : ScoringRule Bool}
    (hS : IsBoundedProperLoss S) (p : Fin T → I) (y : Fin T → Bool) :
    ∃ (u : Fin (T + 1) → Bool → ℝ) (a : I → Fin (T + 1)), (∀ b x, |u b x| ≤ 1) ∧
      IsBestResponse u a ∧
      externalRegret (fun t => Pi.single (a (p t)) 1) (fun t b => -u b (y t)) =
        lossRegret S p y := by
  classical
  -- The actions are the forecasts and the base rate; each costs the loss of its forecast.
  let pt : Fin (T + 1) → I := Fin.lastCases (baseRate y) p
  let u : Fin (T + 1) → Bool → ℝ := fun i b => -S (forecastReport (pt i)) b
  let eu : I → Fin (T + 1) → ℝ := fun q i => (1 - (q : ℝ)) * u i false + q * u i true
  -- At a forecast that is one of the actions, choose that action; elsewhere, any best response.
  have hex : ∀ q : I, ∃ i, (∀ j, eu q j ≤ eu q i) ∧ ((∃ j, pt j = q) → pt i = q) := by
    intro q
    by_cases h : ∃ j, pt j = q
    · obtain ⟨i, hi⟩ := h
      refine ⟨i, fun j => ?_, fun _ => hi⟩
      have := self_le_of_isProper_neg hS.1 q (pt j)
      simp only [eu, u, hi]
      linarith
    · obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (eu q) Finset.univ_nonempty
      exact ⟨i, fun j => hi j (Finset.mem_univ j), fun h' => absurd h' h⟩
  let a : I → Fin (T + 1) := fun q => Classical.choose (hex q)
  have hbest : ∀ q j, eu q j ≤ eu q (a q) := fun q => (Classical.choose_spec (hex q)).1
  have hpt : ∀ t, pt (a (p t)) = p t := fun t =>
    (Classical.choose_spec (hex (p t))).2 ⟨Fin.castSucc t, by simp [pt]⟩
  refine ⟨u, a, fun i b => ?_, (isBestResponse_iff u a).2 fun q b => hbest q b, ?_⟩
  · rw [abs_le]
    exact ⟨by linarith [(hS.2 (pt i) b).2], by linarith [(hS.2 (pt i) b).1]⟩
  · rw [externalRegret_single, lossRegret_eq_sub_baseRate hS.1]
    have e1 : -∑ t, u (a (p t)) (y t) = ∑ t, S (forecastReport (p t)) (y t) := by
      simp only [u, Finset.sum_neg_distrib, neg_neg, hpt]
    have e2 : (fun i => -∑ t, u i (y t)) = fun i => ∑ t, S (forecastReport (pt i)) (y t) := by
      funext i
      simp only [u, Finset.sum_neg_distrib, neg_neg]
    have hmin : Finset.univ.inf' Finset.univ_nonempty
        (fun i => ∑ t, S (forecastReport (pt i)) (y t)) =
          ∑ t, S (forecastReport (baseRate y)) (y t) := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ =>
        (isLeast_sum_baseRate hS.1 y).2 ⟨pt i, rfl⟩)
      exact (Finset.inf'_le _ (Finset.mem_univ (Fin.last T))).trans_eq (by simp [pt])
    rw [e1, e2, hmin]

-- The U-calibration error is nonnegative: the zero rule has zero regret.
theorem uCalibrationError_nonneg {T : ℕ} (p : Fin T → I) (y : Fin T → Bool) :
    0 ≤ uCalibrationError p y := by
  have h := le_ciSup (bddAbove_range_lossRegret p y) ⟨_, isBoundedProperLoss_zero⟩
  have h0 : lossRegret (fun _ _ => 0) p y = 0 := by simp [lossRegret]
  rw [h0] at h
  exact h

-- The U-calibration error is at most twice the horizon.
theorem uCalibrationError_le {T : ℕ} (p : Fin T → I) (y : Fin T → Bool) :
    uCalibrationError p y ≤ 2 * T := by
  have : Nonempty {S : ScoringRule Bool // IsBoundedProperLoss S} :=
    ⟨⟨_, isBoundedProperLoss_zero⟩⟩
  exact ciSup_le fun S => lossRegret_le S.2 p y

-- A bounded best-responding agent's regret is at most the U-calibration error.
theorem externalRegret_le_uCalibrationError {T n : ℕ} (u : Fin (n + 1) → Bool → ℝ)
    (a : I → Fin (n + 1)) (hu : ∀ b x, |u b x| ≤ 1) (ha : IsBestResponse u a)
    (p : Fin T → I) (y : Fin T → Bool) :
    externalRegret (fun t => Pi.single (a (p t)) 1) (fun t b => -u b (y t)) ≤
      uCalibrationError p y := by
  obtain ⟨S, hS, hS'⟩ := exists_lossRegret_eq_agentRegret u a hu ha p y
  rw [← hS']
  exact le_ciSup (bddAbove_range_lossRegret p y) ⟨S, hS⟩

-- The supremum defining the U-calibration error is attained. The regret of a loss depends only on
-- its values at the forecasts and the base rate; these values range over a compact polytope, on
-- which the regret, a linear function of them, has a maximum, and a maximizer is the vector of
-- values of a bounded proper loss.
theorem exists_lossRegret_eq_uCalibrationError {T : ℕ} (p : Fin T → I) (y : Fin T → Bool) :
    ∃ S, IsBoundedProperLoss S ∧ lossRegret S p y = uCalibrationError p y := by
  classical
  set Fs : Finset I := insert (baseRate y) (Finset.univ.image p) with hFs
  have hp : ∀ t, p t ∈ Fs := fun t => by simp [hFs]
  have hβ : baseRate y ∈ Fs := by simp [hFs]
  -- The regret of a vector of losses at the forecasts and the base rate.
  let R : (Fs → Bool → ℝ) → ℝ := fun v =>
    ∑ t, v ⟨p t, hp t⟩ (y t) - ∑ t, v ⟨baseRate y, hβ⟩ (y t)
  -- The vectors of losses in `[-1, 1]` for which every forecast of `Fs` minimizes its own
  -- expected loss.
  let K : Set (Fs → Bool → ℝ) := {v | ∀ f b, v f b ∈ Set.Icc (-1 : ℝ) 1} ∩
    {v | ∀ f g : Fs, (1 - ((f : I) : ℝ)) * v f false + ((f : I) : ℝ) * v f true ≤
      (1 - ((f : I) : ℝ)) * v g false + ((f : I) : ℝ) * v g true}
  have hKc : IsCompact K := by
    have hbox : IsCompact (Set.univ.pi fun _ : Fs => Set.univ.pi fun _ : Bool =>
        Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    refine hbox.of_isClosed_subset ?_ ?_
    · refine IsClosed.inter ?_ ?_
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun f => isClosed_iInter fun b =>
          isClosed_Icc.preimage (continuous_apply_apply f b)
      · simp only [Set.ofPred_forall]
        refine isClosed_iInter fun f => isClosed_iInter fun g => isClosed_le ?_ ?_
        · exact (continuous_const.mul (continuous_apply_apply f false)).add
            (continuous_const.mul (continuous_apply_apply f true))
        · exact (continuous_const.mul (continuous_apply_apply g false)).add
            (continuous_const.mul (continuous_apply_apply g true))
    · rintro v ⟨hv, -⟩ f - b -
      exact hv f b
  have hK0 : (0 : Fs → Bool → ℝ) ∈ K :=
    ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, fun _ _ => by simp⟩
  have hRc : Continuous R :=
    (continuous_finsetSum _ fun t _ =>
      continuous_apply_apply (ρ := fun (_ : Fs) (_ : Bool) => ℝ) ⟨p t, hp t⟩ (y t)).sub
      (continuous_finsetSum _ fun t _ =>
        continuous_apply_apply (ρ := fun (_ : Fs) (_ : Bool) => ℝ) ⟨baseRate y, hβ⟩ (y t))
  obtain ⟨v, hvK, hvmax⟩ := hKc.exists_isMaxOn ⟨0, hK0⟩ hRc.continuousOn
  -- Every bounded proper loss has regret at most `R v`.
  have hle : ∀ S : {S : ScoringRule Bool // IsBoundedProperLoss S}, lossRegret S.1 p y ≤ R v := by
    intro S
    have hw : (fun (f : Fs) (b : Bool) => S.1 (forecastReport f) b) ∈ K :=
      ⟨fun f b => S.2.2 f b, fun f g => self_le_of_isProper_neg S.2.1 f g⟩
    rw [lossRegret_eq_sub_baseRate S.2.1]
    exact isMaxOn_iff.1 hvmax _ hw
  -- The loss of a report is the loss of a best element of `Fs` for its forecast, the forecast
  -- itself when it lies in `Fs`.
  have hex : ∀ r : I, ∃ f : Fs, (∀ g : Fs, (1 - (r : ℝ)) * v f false + r * v f true ≤
      (1 - (r : ℝ)) * v g false + r * v g true) ∧ ∀ hr : r ∈ Fs, f = ⟨r, hr⟩ := by
    intro r
    by_cases hr : r ∈ Fs
    · exact ⟨⟨r, hr⟩, fun g => hvK.2 ⟨r, hr⟩ g, fun _ => rfl⟩
    · obtain ⟨f, -, hf⟩ := Finset.exists_min_image Finset.univ
        (fun f : Fs => (1 - (r : ℝ)) * v f false + r * v f true)
        ⟨⟨baseRate y, hβ⟩, Finset.mem_univ _⟩
      exact ⟨f, fun g => hf g (Finset.mem_univ g), fun h => absurd h hr⟩
  choose a ha hfix using hex
  let S : ScoringRule Bool := fun q b => v (a (Set.projIcc 0 1 zero_le_one (q true))) b
  have hSf : ∀ (r : I) (b : Bool), S (forecastReport r) b = v (a r) b := by
    intro r b
    simp [S, forecastReport_eq, Set.projIcc_val]
  have hSprop : IsProper Bool fun q b => -S q b := by
    intro w q hw hq
    obtain ⟨r, rfl⟩ := exists_forecastReport_eq hw
    obtain ⟨s, rfl⟩ := exists_forecastReport_eq hq
    rw [expectedScore_forecastReport, expectedScore_forecastReport]
    simp only [hSf]
    have := ha r (a s)
    linarith
  have hS : IsBoundedProperLoss S := ⟨hSprop, fun r b => by rw [hSf]; exact hvK.1 _ _⟩
  have hRS : lossRegret S p y = R v := by
    rw [lossRegret_eq_sub_baseRate hSprop]
    have e1 : ∀ t, a (p t) = ⟨p t, hp t⟩ := fun t => hfix (p t) (hp t)
    have e2 : a (baseRate y) = ⟨baseRate y, hβ⟩ := hfix (baseRate y) hβ
    simp only [hSf, e1, e2, R]
  have hne : Nonempty {S : ScoringRule Bool // IsBoundedProperLoss S} :=
    ⟨⟨_, isBoundedProperLoss_zero⟩⟩
  refine ⟨S, hS, le_antisymm (le_ciSup (bddAbove_range_lossRegret p y) ⟨S, hS⟩) ?_⟩
  rw [hRS]
  exact ciSup_le hle

/-- **U-calibration error as the largest regret of a best-responding agent.** For forecasts
$p_1, \dots, p_T \in [0,1]$ of outcomes $y_1, \dots, y_T \in \{\mathrm{false}, \mathrm{true}\}$,
consider the agents with a nonempty finite set $A$ of actions, utilities $u(a, b) \in [-1, 1]$
for action $a$ and outcome $b$, and a selection $a^* : [0,1] \to A$ of a best response to every
forecast: $(1 - r)\, u(a, \mathrm{false}) + r\, u(a, \mathrm{true}) \le
(1 - r)\, u(a^*(r), \mathrm{false}) + r\, u(a^*(r), \mathrm{true})$ for all $r \in [0,1]$ and
$a \in A$. The U-calibration error (the supremum, over the scoring rules $S$ on the outcomes
such that $\sum_b w(b)\, S(w, b) \le \sum_b w(b)\, S(q, b)$ for all probability distributions
$w$ and $q$ on the outcomes and $-1 \le S(q_r, b) \le 1$ for all $r \in [0,1]$ and outcomes $b$,
of $\sum_t S(q_{p_t}, y_t) - \inf_{r \in [0,1]} \sum_t S(q_r, y_t)$, where $q_r$ gives the
outcome true probability $r$ and false probability $1 - r$) is the largest regret

$$\max_{a \in A} \sum_{t=1}^T u(a, y_t) - \sum_{t=1}^T u(a^*(p_t), y_t)$$

of such an agent against the best fixed action in hindsight: every such agent's regret is at
most the U-calibration error, and some such agent's regret equals it.

Source: [R. Kleinberg, R. Paes Leme, J. Schneider and Y. Teng, *U-Calibration: Forecasting for
an Unknown Agent* (§2.3, Lemma 3, p. 7, and §4.1, p. 10)][kleinberg2023ucalibration]; that some
such agent attains the U-calibration error, and the agent with finitely many actions and the same
regret built from any bounded proper loss, are introduced here. -/
theorem isGreatest_agentRegret_uCalibrationError {T : ℕ} (p : Fin T → I) (y : Fin T → Bool) :
    IsGreatest {r | ∃ (n : ℕ) (u : Fin (n + 1) → Bool → ℝ) (a : I → Fin (n + 1)),
      (∀ b x, |u b x| ≤ 1) ∧ IsBestResponse u a ∧
        r = externalRegret (fun t => Pi.single (a (p t)) 1) (fun t b => -u b (y t))}
      (uCalibrationError p y) := by
  obtain ⟨S, hS, hSeq⟩ := exists_lossRegret_eq_uCalibrationError p y
  obtain ⟨u, a, hu, ha, h⟩ := exists_agentRegret_eq_lossRegret hS p y
  refine ⟨⟨T, u, a, hu, ha, by rw [h, hSeq]⟩, ?_⟩
  rintro _ ⟨n, u, a, hu, ha, rfl⟩
  exact externalRegret_le_uCalibrationError u a hu ha p y

end MathlibExt.GameTheory.UCalibration
