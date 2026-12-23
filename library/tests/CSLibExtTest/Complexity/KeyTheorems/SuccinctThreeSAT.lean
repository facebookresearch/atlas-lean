/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSAT

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

/-- Succinct 3SAT is decided by a nondeterministic machine in exponential time. -/
example : ∃ p : Polynomial ℕ, langOf succinctThreeSatDec ∈ NTIME fun n => 2 ^ p.eval n :=
  succinct_three_sat_nexp_complete.1

/-- Each problem in `NEXP` is succinct 3SAT after a polynomial-time map of the instances. -/
example (L : DecisionProblem) (hL : L ∈ NEXP) :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, L x = succinctThreeSatDec (f x) :=
  succinct_three_sat_nexp_complete.2 L hL

/-- Succinct 3SAT reduces to itself. -/
example : Cslib.CookLevin.PolyManyOneRed succinctThreeSatDec succinctThreeSatDec :=
  succinct_three_sat_nexp_complete.2 _ succinct_three_sat_nexp_complete.1

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete
