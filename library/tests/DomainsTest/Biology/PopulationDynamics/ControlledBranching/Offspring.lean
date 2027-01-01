/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.ControlledBranching.Geometric
import Domains.Biology.PopulationDynamics.ControlledBranching.Poisson

/-! # Contrasting offspring laws for the same one-trial control -/

open Domains.Biology.PopulationDynamics.ControlledBranching MeasureTheory ProbabilityTheory
open scoped NNReal

-- With one trial the geometric law splits into two independent families, but the Poisson
-- law cannot. Both laws here are compounded with exactly the same binomial control.
example {p q : unitInterval} (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hq : 0 < (q : ℝ)) :
    Splits 2 ((binomial 1 p).bind (geometricMeasure q).convPow) ∧
    ¬Splits 2 ((binomial 1 p).bind (poissonMeasure 1).convPow) := by
  refine ⟨geometric_infinitelyDivisible 1 p q hq 2 (by decide), ?_⟩
  intro h
  exact (by decide : ¬2 ∣ 1) (dvd_of_poisson_split (by decide) hp hp' (by simp) h)

example (p : unitInterval) : Splits 2 (binomial 6 p) := binomial_splits (by decide) p
