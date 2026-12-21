/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.IteratedSurvivalGame
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr

/-!
# Definitions for the end-game defections of the iterated survival game

The divided difference of real powers (`powerDifference`), the real-index extension of the gain
from defecting at the end of the game against a cooperator (`defectionGain`), the loner-survival
cutoff (`lonerCutoff`), the interior switch point (`optimalSwitchPoint`) and best replies to the
fully cooperative strategy (`BestReply`). The module
`Domains.Biology.Ecology.OptimalEndGameDefections` proves the optimal number of end-game
defections and the loner cutoff.

## References

* O. Salagnac and J. Wakeley, "The consequences of switching strategies in a two-player iterated
  survival game", Journal of Mathematical Biology 82 (2021), Article 17, Sect. 3.
-/

@[expose] public section

namespace Domains.Biology.Ecology.OptimalEndGameDefections

open Domains.Biology.Ecology.IteratedSurvivalGame

/-- The divided difference of real powers, with its diagonal limit. For natural `t`,
this is the finite geometric sum, including when the two positive bases coincide. -/
noncomputable def powerDifference (u v t : ℝ) : ℝ :=
  if u = v then t * v ^ (t - 1) else (u ^ t - v ^ t) / (u - v)

/-- Real-index extension of the gain against cooperation, divided by `a^(2*n)`.
The diagonal limits retain the cases `q = a²` and `q = bc`. -/
noncomputable def defectionGain (a b c q : ℝ) (t : ℝ) : ℝ :=
  let x := b * c / a ^ 2
  let y := q / a ^ 2
  x ^ t - 1 + c * (1 - b) / a ^ 2 * powerDifference y x t -
    a * (1 - a) / a ^ 2 * powerDifference y 1 t

/-- The loner-survival cutoff
`a₀* = (c - a) / (c - a + a² - bc) · a² + (a² - bc) / (c - a + a² - bc) · a`.
When $c > a$ and $a^2 > bc$, the two weights are positive and sum to one, so this is a weighted
average of $a^2$ and $a$ (Salagnac and Wakeley, Eq. (20)). -/
noncomputable def lonerCutoff (a b c : ℝ) : ℝ :=
  (c - a) / (c - a + a ^ 2 - b * c) * a ^ 2 +
    (a ^ 2 - b * c) / (c - a + a ^ 2 - b * c) * a

/-- The interior switch point of Salagnac and Wakeley, Eq. (15):
`log ((a(1 - a)(q - bc) / ((q - c)(q - a²)) - c(1 - b) / (q - c)) · log (q / a²) / log (bc / a²))`
divided by `log (bc / q)`. Under the theorem's strictly interior Prisoner's Dilemma hypotheses, if
the loner survival probability is below the cutoff and differs from $a^2$, $bc$ and $c$, the
positive real maximizer equals this expression. At $q = a^2$ or $q = bc$ the theorem still gives a
maximizer, but not by this formula. -/
noncomputable def optimalSwitchPoint (a b c q : ℝ) : ℝ :=
  Real.log (((a * (1 - a) * (q - b * c) / ((q - c) * (q - a ^ 2)) -
    c * (1 - b) / (q - c)) * Real.log (q / a ^ 2) / Real.log (b * c / a ^ 2))) /
    Real.log (b * c / q)

/-- A feasible switching strategy maximizing the existing survival payoff against `S₀`.
Equality of payoffs is allowed. -/
def BestReply (a b c d q : unitInterval) (n j : ℕ) : Prop :=
  j ≤ n ∧ IsMaxOn (fun k => survivalProb a b c d q n k 0) (Set.Icc 0 n) j

end Domains.Biology.Ecology.OptimalEndGameDefections
