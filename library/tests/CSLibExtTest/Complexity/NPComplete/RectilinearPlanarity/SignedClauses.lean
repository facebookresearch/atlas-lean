/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.SignedClauses

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : Soluble (compileGates [[(0,true),(0,true),(0,true)]]) := by
  let i : MonotoneThreeSat.MonotoneThreeSatInstance := (1, [[(0,true),(0,true),(0,true)]])
  apply (compileGates_iff (i := i) (by simp [i, MonotoneThreeSat.WellFormed])).mpr
  exact ⟨[true], rfl, by simp [i]⟩

example : Soluble (compileGates []) := ⟨fun _ => false, by simp [compileGates]⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
