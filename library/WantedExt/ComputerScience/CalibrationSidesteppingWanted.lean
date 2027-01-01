/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.SequentialCalibration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Calibration lower bounds via sidestepping (wanted)

For online binary forecasting against randomized adaptive adversaries
(`Cslib.MachineLearning.SequentialCalibration`),
`exists_adaptiveAdversary_le_expectedCalibrationError` states, as wanted, Qiao and Valiant's lower
bound of order $T^c / \sqrt{\log T}$, with $c > 0.528$, on the expected calibration error that
some adaptive adversary forces on every forecaster over $T$ rounds, together with the bound of
order $\sqrt{T}$ forced by independent fair coins.

## References

* [M. Qiao, G. Valiant, *Stronger Calibration Lower Bounds via Sidestepping* (§1, Theorem
  1)][qiao2021sidestepping]
-/

public section

namespace WantedExt.ComputerScience.CalibrationSidesteppingWanted

open Cslib.MachineLearning.SequentialCalibration

/-- **Calibration error must exceed $T^{0.528}$ against adaptive adversaries.** In online binary
forecasting over $T$ rounds, a forecaster (`Forecaster`) fixes a finite set $P \subseteq [0, 1]$ of
allowed forecasts, and in each round $t$ it forecasts some $p_t \in P$ while an adaptive adversary
(`AdaptiveAdversary`) picks a bit $y_t \in \{0, 1\}$. Either player may randomize, and each may use
the forecasts and bits of the earlier rounds, but not the other player's move in the same round.
The $\ell_1$ calibration error after $T$ rounds is $\sum_{p \in P} |m_p - p\, n_p|$, where $n_p$
counts the rounds with forecast $p$ and $m_p$ those of them with bit $1$; its expectation is
`Forecaster.expectedCalibrationError`. Let $\alpha = \log 8 / \log 255$,
$\beta = \log(9/2) / \log 255$ and $c = (2\beta + 1) / (\alpha + 2\beta + 2)$. Then:

1. $c > 0.528$;
2. for some $C > 0$ and $T_0$, for every $T \ge T_0$ there is an adaptive adversary against which
   every forecaster has expected calibration error after $T$ rounds at least
   $C\, T^c / \sqrt{\log T}$ and at least $C\, T^{0.528}$;
3. for some $C > 0$ and $T_0$, against an adversary whose bits are independent fair coins (bit $1$
   with probability $1/2$ in every round, whatever the history), every forecaster has expected
   calibration error after $T$ rounds at least $C \sqrt{T}$, for every $T \ge T_0$.

Source: [M. Qiao, G. Valiant, *Stronger Calibration Lower Bounds via Sidestepping* (§1, Theorem
1, for items 1 and 2; §1, the paragraph on the known lower bound before §1.1, for item
3)][qiao2021sidestepping]. -/
theorem_wanted exists_adaptiveAdversary_le_expectedCalibrationError :
    let α : ℝ := Real.log 8 / Real.log 255
    let β : ℝ := Real.log (9 / 2) / Real.log 255
    let c : ℝ := (2 * β + 1) / (α + 2 * β + 2)
    (0.528 : ℝ) < c ∧
      (∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∃ A : AdaptiveAdversary, ∀ F : Forecaster,
        C * (T : ℝ) ^ c / Real.sqrt (Real.log T) ≤ F.expectedCalibrationError A T ∧
          C * (T : ℝ) ^ (0.528 : ℝ) ≤ F.expectedCalibrationError A T) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ A : AdaptiveAdversary,
        (∀ t h, A t h true = 2⁻¹) → ∀ F : Forecaster,
          C * Real.sqrt T ≤ F.expectedCalibrationError A T

end WantedExt.ComputerScience.CalibrationSidesteppingWanted
