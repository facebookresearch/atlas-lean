/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue
import CSLibExt.Computability.Complexity.SpaceInclusions

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

/-- A deterministic multi-tape machine decides Succinct Circuit Value in exponential time. -/
example : ∃ d, langOf succinctCircuitValueDec ∈
    Cslib.Turing.MultiTapeTM.DTIME fun n => 2 ^ (n ^ d) :=
  succinct_circuit_value_exp_complete.1

/-- Each problem in `EXP` is Succinct Circuit Value after a polynomial-time map of the instances. -/
example (L : DecisionProblem) (hL : L ∈ EXP) :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, L x = succinctCircuitValueDec (f x) :=
  succinct_circuit_value_exp_complete.2 L hL

/-- Each problem in polynomial space reduces to Succinct Circuit Value. -/
example (L : DecisionProblem) (hL : L ∈ PSPACE) :
    Cslib.CookLevin.PolyManyOneRed L succinctCircuitValueDec :=
  succinct_circuit_value_exp_complete.2 L (PSPACESubsetEXP.pspace_subset_exp hL)

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete
