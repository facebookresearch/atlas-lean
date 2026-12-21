/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.DeterministicCalibration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Online binary forecasting against adaptive adversaries

In online binary forecasting over `T` rounds, a forecaster first fixes a finite set `P ⊆ [0, 1]`
of allowed forecasts. In each round `t` it forecasts some `p_t ∈ P` while an adversary chooses a
bit `y_t ∈ {0, 1}`. Both choices may be random and may depend on the forecasts and bits of the
earlier rounds, but not on the other player's choice in the same round. The `ℓ₁` calibration
error after `T` rounds is `∑_{p ∈ P} |m_p - p n_p|`, where `n_p` is the number of rounds with
forecast `p` and `m_p` the number of those with bit `1`.

Strategies are behavioural: for each round and each history of the earlier forecasts and bits, a
probability mass function on the next move; deterministic strategies are those whose probability
mass functions are point masses. The adversary reads the earlier forecasts as real numbers, so
its type does not depend on the forecaster's set of allowed forecasts.

## Main definitions

* `AdaptiveAdversary`: a randomized adaptive adversary.
* `Forecaster`: a randomized forecaster with a finite set of allowed forecasts in `[0, 1]`.
* `Forecaster.playLaw`: the law of the forecasts and bits of the first `n` rounds of a forecaster
  against an adversary; the two moves of a round are drawn independently given the earlier
  rounds.
* `Forecaster.expectedCalibrationError`: the expected `ℓ₁` calibration error after `T` rounds,
  the expectation of `T` times
  `MathlibExt.GameTheory.DeterministicCalibration.l1CalibrationError`. For forecasts in a finite
  set `P`, `MathlibExt.GameTheory.DeterministicCalibration.mul_l1CalibrationError_eq_sum` writes
  `T` times that error as `∑_{p ∈ P} |m_p - p n_p|`.

## Main results

* `Forecaster.playLaw_succ_snoc`: the probability of the first `n + 1` rounds is that of the
  first `n` rounds times the probabilities of the forecast and of the bit of the last round.
* `Forecaster.expectedCalibrationError_eq_sum`: the expected calibration error as a finite sum.

## References

* [M. Qiao, G. Valiant, *Stronger Calibration Lower Bounds via Sidestepping*][qiao2021sidestepping]
-/

@[expose] public section

namespace Cslib.MachineLearning.SequentialCalibration

open MeasureTheory Finset MathlibExt.GameTheory.DeterministicCalibration

/-- A **randomized adaptive adversary** $A$ gives, for each round $t$ and each history
$h = ((p_0, y_0), \dots, (p_{t-1}, y_{t-1}))$ of the forecasts $p_s \in \mathbb{R}$ and bits
$y_s \in \{0, 1\}$ of the earlier rounds $s < t$, a probability distribution $A_t(h)$ on the
bit $y_t \in \{0, 1\}$ of round $t$. Rounds are counted from $0$.

Source: [M. Qiao, G. Valiant, *Stronger Calibration Lower Bounds via Sidestepping*
(§1.1)][qiao2021sidestepping]. -/
abbrev AdaptiveAdversary : Type := (t : ℕ) → (Fin t → ℝ × Bool) → PMF Bool

/-- A **randomized forecaster** $F$ is a finite set $P \subseteq [0, 1]$ of allowed forecasts
together with, for each round $t$ and each history
$h = ((p_0, y_0), \dots, (p_{t-1}, y_{t-1}))$ of the forecasts $p_s \in \mathbb{R}$ and bits
$y_s \in \{0, 1\}$ of the earlier rounds $s < t$, a probability distribution $F_t(h)$ on $P$,
the law of the forecast $p_t$ of round $t$. Rounds are counted from $0$.

Source: [M. Qiao, G. Valiant, *Stronger Calibration Lower Bounds via Sidestepping*
(§1.1)][qiao2021sidestepping]. -/
structure Forecaster where
  /-- The finite set of allowed forecasts. -/
  allowed : Finset ℝ
  /-- The allowed forecasts lie in $[0, 1]$. -/
  allowed_subset : (allowed : Set ℝ) ⊆ Set.Icc 0 1
  /-- The law of the forecast of round $t$ given the history of the earlier rounds. -/
  forecast : (t : ℕ) → (Fin t → ℝ × Bool) → PMF allowed

namespace Forecaster

/-- The **law of the play** of a forecaster $F$, with allowed forecasts $P$, against an adaptive
adversary $A$: the probability distribution $\mu_n$ on the sequences
$h = ((p_0, y_0), \dots, (p_{n-1}, y_{n-1})) \in (P \times \{0, 1\})^n$ of the forecasts and
bits of the first $n$ rounds. For $n = 0$ it is the point mass at the empty sequence. For $n + 1$
rounds it draws $h$ from $\mu_n$, then a forecast $p_n$ from $F_n(h)$ and, independently, a bit
$y_n$ from $A_n(h)$, with the forecasts of $h$ read as real numbers, and appends $(p_n, y_n)$ to
$h$.

Source: [M. Qiao, G. Valiant, *Stronger Calibration Lower Bounds via Sidestepping*
(§1.1)][qiao2021sidestepping]. -/
noncomputable def playLaw (F : Forecaster) (A : AdaptiveAdversary) :
    (n : ℕ) → PMF (Fin n → F.allowed × Bool)
  | 0 => PMF.pure finZeroElim
  | n + 1 => (playLaw F A n).bind fun h ↦
      (F.forecast n (Prod.map Subtype.val id ∘ h)).bind fun p ↦
        (A n (Prod.map Subtype.val id ∘ h)).map fun y ↦ Fin.snoc h (p, y)

/-- The **expected $\ell_1$ calibration error** after $T$ rounds of a forecaster $F$ against an
adaptive adversary $A$: the expectation, over the forecasts $p_t$ and bits $y_t$ of the rounds
$t < T$ drawn from the law of the play $\mu_T$, of

$$\sum_{v} \Big| \sum_{t < T,\ p_t = v} (y_t - v) \Big|,$$

the outer sum running over the distinct forecasts $v$ that occur; this is $T$ times the
$\ell_1$ calibration error of the forecasts and bits.

Source: [M. Qiao, G. Valiant, *Stronger Calibration Lower Bounds via Sidestepping*
(§1.1)][qiao2021sidestepping]. -/
noncomputable def expectedCalibrationError (F : Forecaster) (A : AdaptiveAdversary) (T : ℕ) :
    ℝ :=
  ∫ h, (T : ℝ) * l1CalibrationError (fun t ↦ ((h t).1 : ℝ)) (fun t ↦ (h t).2)
    ∂(F.playLaw A T).toMeasure

variable (F : Forecaster) (A : AdaptiveAdversary)

@[simp]
theorem playLaw_zero : F.playLaw A 0 = PMF.pure finZeroElim := rfl

theorem playLaw_succ (n : ℕ) :
    F.playLaw A (n + 1) = (F.playLaw A n).bind fun h ↦
      (F.forecast n (Prod.map Subtype.val id ∘ h)).bind fun p ↦
        (A n (Prod.map Subtype.val id ∘ h)).map fun y ↦ Fin.snoc h (p, y) := rfl

/-- **The law of the play is a product of the players' conditional laws.** For a forecaster $F$
and an adaptive adversary $A$, the probability under the law of the play $\mu_{n+1}$ that the
first $n$ rounds are $h$ and that round $n$ has forecast $p$ and bit $y$ is
$\mu_n(h) \cdot F_n(h)(p) \cdot A_n(h)(y)$, with the forecasts of $h$ read as real numbers.

Source: derived here. -/
theorem playLaw_succ_snoc (n : ℕ) (h : Fin n → F.allowed × Bool) (p : F.allowed) (y : Bool) :
    F.playLaw A (n + 1) (Fin.snoc h (p, y)) =
      F.playLaw A n h * F.forecast n (Prod.map Subtype.val id ∘ h) p *
        A n (Prod.map Subtype.val id ∘ h) y := by
  rw [playLaw_succ, PMF.bind_apply, tsum_eq_single h]
  · rw [PMF.bind_apply, tsum_eq_single p, PMF.map_apply, tsum_eq_single y]
    · simp [mul_assoc]
    · intro y' hy'
      simp [Fin.snoc_inj, Ne.symm hy']
    · intro p' hp'
      simp [PMF.map_apply, Fin.snoc_inj, Ne.symm hp']
  · intro h' hh'
    simp [PMF.bind_apply, PMF.map_apply, Fin.snoc_inj, Ne.symm hh']

/-- **The expected calibration error is a finite sum.** The expected $\ell_1$ calibration error
of a forecaster $F$ against an adaptive adversary $A$ after $T$ rounds is the sum, over the
sequences $h = ((p_0, y_0), \dots, (p_{T-1}, y_{T-1}))$ of allowed forecasts and bits, of
$\mu_T(h) \cdot \sum_{v} \big| \sum_{t < T,\ p_t = v} (y_t - v) \big|$, where $\mu_T$ is the
law of the play.

Source: derived here. -/
theorem expectedCalibrationError_eq_sum (T : ℕ) :
    F.expectedCalibrationError A T = ∑ h, (F.playLaw A T h).toReal *
      ((T : ℝ) * l1CalibrationError (fun t ↦ ((h t).1 : ℝ)) (fun t ↦ (h t).2)) := by
  rw [expectedCalibrationError, PMF.integral_eq_sum]
  simp only [smul_eq_mul]

end Forecaster

end Cslib.MachineLearning.SequentialCalibration
