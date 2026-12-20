/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.DinurGapAmplificationDefs
import Mathlib.Algebra.Field.Rat

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification

/-- An instance without constraints is well-formed and has value `1` under every assignment. -/
example (assign : Fin 2 → Fin 3) :
    CSPWellFormed (2, 3, []) ∧ cspVal (2, 3, []) assign = 1 := by
  simp [CSPWellFormed, cspVal]

/-- One constraint between two variables that allows every pair of labels is satisfied. -/
example : cspVal (2, 2, [(0, 1, [(0, 0), (0, 1), (1, 0), (1, 1)])]) (fun _ => 0) = 1 := by
  simp [cspVal, cspConstraintSat]

/-- A constraint naming a variable out of range is never satisfied. -/
example (assign : Fin 1 → Fin 1) : cspVal (1, 1, [(0, 5, [(0, 0)])]) assign = 0 := by
  simp [cspVal, cspConstraintSat]

end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification
