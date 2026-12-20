/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.SpatialMoranSurvival
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Comparison bounds for survival on higher-dimensional lattices

The probabilities below use the jump chain on configurations, not an assumed Markov chain on
their cardinalities. Only the comparison bounds are deferred here.
-/

@[expose] public section

open Filter Topology MeasureTheory
open Domains.Biology.PopulationDynamics.SpatialMoran

namespace WantedExt.Biology.SpatialMoran

/-- The upper comparison bound is `(1 + ((2d-1+r)(1+(2d-1)r))/(2d(2d-1)(r²-1)))⁻¹`.
Its application is for integer `d ≥ 2` and `r > 1`; the expression uses totalized division.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, (6.5).
-/
noncomputable def upper (d r : ℝ) : ℝ :=
  (1 + ((2 * d - 1 + r) * (1 + (2 * d - 1) * r)) / (2 * d * (2 * d - 1) * (r ^ 2 - 1)))⁻¹

/-- `I(d)` is the Lebesgue integral of `exp(−x^((d−1)/d))` on the positive real half-line.
It is used for integer `d ≥ 2`; the integral is totalized in other cases.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, Proposition 6.3.
-/
noncomputable def integralFactor (d : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ ((d - 1) / d)))

/-- For integer dimension `d ≥ 2` and fitness `r > 1`, the lower comparison bound is
`(1/p + ((1−p)/p) I(d) C₂^(−d/(d−1)))⁻¹`, with `p=2dr/((2d−1)+(2d+1)r)`,
`C₁=(r−1)/(2d(1+(2d−1)r))` and `C₂=2C₁/(2d+1)`. The formula is totalized for real inputs.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, (6.3), (6.6), (6.7).
-/
noncomputable def lower (d r : ℝ) : ℝ :=
  let p := 2 * d * r / ((2 * d - 1) + (2 * d + 1) * r)
  let c₁ := (r - 1) / (2 * d * (1 + (2 * d - 1) * r))
  let c₂ := 2 * c₁ / (2 * d + 1)
  (1 / p + ((1 - p) / p) * integralFactor d * c₂ ^ (-d / (d - 1)))⁻¹

/-- From one mutant at the origin, survival has probability at most
`(1 + ((2d-1+r)(1+(2d-1)r))/(2d(2d-1)(r²-1)))⁻¹`.

* `d ≥ 2` is the integer lattice dimension.
* `r > 1` is the mutant fitness.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, Proposition 6.1, (6.5).
-/
theorem_wanted survival_le_comparison (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr : 1 < r) :
  survival r (StatMech.Lattice.candFinset d 0) {0} ≤ upper d r

/-- Starting with one mutant at the origin, survival has probability at least
`(1/p + ((1-p)/p) I C₂^(-d/(d-1)))⁻¹`, and this bound is strictly positive.

* `d ≥ 2` is the integer lattice dimension.
* `r > 1` is the mutant fitness.
Here `p=2dr/((2d-1)+(2d+1)r)`, `I=∫₀^∞ exp(-x^((d-1)/d)) dx`,
`C₁=(r-1)/(2d(1+(2d-1)r))`, and `C₂=2C₁/(2d+1)`.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, Proposition 6.3, (6.7),
Corollary 6.4.
-/
theorem_wanted positive_lower_le_survival (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr : 1 < r) :
  0 < lower d r ∧ lower d r ≤ survival r (StatMech.Lattice.candFinset d 0) {0}

/-- In dimension `d ≥ 2`, the upper bound at fitness `1+β`, divided by `β`, tends to `2−1/d`
as `β` tends to zero through positive values; the upper bound tends to `2d/(2d+1)` at infinity.
These limits concern the bound, not the survival probability itself.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §6.2 after (6.5).
-/
theorem_wanted upper_asymptotics (d : ℕ) (hd : 2 ≤ d) :
  Tendsto (fun β : ℝ => upper d (1 + β) / β) (𝓝[>] 0) (𝓝 (2 - 1 / (d : ℝ))) ∧
    Tendsto (fun β : ℝ => upper d (1 + β)) atTop (𝓝 (2 * (d : ℝ) / (2 * d + 1)))

/-- In dimension `d ≥ 2`, the lower bound at fitness `1+β`, divided by `β^(d/(d−1))`, tends
from the positive side at zero to `I(d)⁻¹ (2d²(2d+1))^(−d/(d−1))`, where
`I(d)=∫₀^∞ exp(-x^((d-1)/d)) dx`.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §6.3 after (6.7).
-/
theorem_wanted lower_weak_selection (d : ℕ) (hd : 2 ≤ d) :
  Tendsto (fun β : ℝ => lower d (1 + β) / β ^ ((d : ℝ) / (d - 1))) (𝓝[>] 0)
    (𝓝 ((integralFactor d)⁻¹ * (2 * (d : ℝ) ^ 2 * (2 * d + 1)) ^ (-(d : ℝ) / (d - 1))))

end WantedExt.Biology.SpatialMoran
