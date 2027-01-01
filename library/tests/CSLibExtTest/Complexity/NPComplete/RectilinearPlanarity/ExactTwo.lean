/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.ExactTwo

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open ThreeDimensionalIsingSpinGlass (spin)

example : Gate.holds ((0,true),(0,false),(2,false),(2,true)) (fun _ => true) := by
  simp [Gate.holds, signal, spin]

example : ¬ ∃ t u v : Bool,
    spin false + spin false + spin t + spin u = 0 ∧
    spin (!t) + spin false + spin false + spin v = 0 := by
  rw [clause_table]
  simp

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
