/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Event kernel of a virus growth model in a cell population

The combined event rates and the event-step kernel of the stochastic model of virus growth in a
population of healthy and infected cells.
-/

@[expose] public section

namespace WantedExt.Biology.VirusLyticAggressivenessWanted

open scoped ENNReal NNReal

/-- The combined rate of all healthy reproduction, infected reproduction, and lysis events
from `s` to `z`. Events with the same destination, including self-loops, are added.
The two coordinates count healthy and infected cells, respectively. -/
noncomputable def eventRate (p γ : PMF ℕ) (lambda : ℝ≥0) (s z : ℕ × ℕ) : ℝ≥0∞ :=
  (∑' k : ℕ, if z = (s.1 + k - 1, s.2) then (s.1 : ℝ≥0∞) * p k else 0) +
  (∑' k : ℕ, if 1 ≤ k ∧ z = (s.1, s.2 + k - 1)
    then (s.2 : ℝ≥0∞) * p k else 0) +
  (∑' k : ℕ, if z = (s.1 - min s.1 k, s.2 - 1 + min s.1 k)
    then (s.2 : ℝ≥0∞) * (p 0 + (lambda : ℝ≥0∞)) * γ k else 0)

/-- The event-step kernel of the virus model. The total event rate is `x + (1 + lambda) y`;
at `(0, 0)` the kernel stays put. The normalization counts self-loop events as well as
departures, so repeated destinations are aggregated before taking probabilities. -/
def IsVirusKernel (p γ : PMF ℕ) (lambda : ℝ≥0) (P : (ℕ × ℕ) → PMF (ℕ × ℕ)) : Prop :=
  ∀ s, if s = (0, 0) then P s = PMF.pure s else
    ∀ z, P s z = eventRate p γ lambda s z /
      ((s.1 : ℝ≥0∞) + (1 + (lambda : ℝ≥0∞)) * (s.2 : ℝ≥0∞))

end WantedExt.Biology.VirusLyticAggressivenessWanted
