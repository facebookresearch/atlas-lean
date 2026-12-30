/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Routing

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : ∃ p, (board 0 0).Draws (weights 0 []) p :=
  (routed_iff (c := 0) (gs := []) (by simp [Bounded])).mpr
    ⟨fun _ => false, by simp⟩

example : ∃ p, (board 1 1).Draws
    (weights 1 [((0,true),(0,false),(0,true),(0,false))]) p := by
  let gs : List Gate := [((0,true),(0,false),(0,true),(0,false))]
  have hs : Soluble gs := ⟨fun _ => false, by
    simp [gs,Gate.holds,signal,ThreeDimensionalIsingSpinGlass.spin]⟩
  exact (routed_iff (c := 1) (gs := gs) (by simp [gs,Bounded,names])).mpr hs

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
