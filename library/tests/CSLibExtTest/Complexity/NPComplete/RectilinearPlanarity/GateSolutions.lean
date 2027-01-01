/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.GateSolutions

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open ThreeDimensionalIsingSpinGlass (spin)

example (v h : ℕ → ℕ → ℤ)
    (f : OnGate 1 ((0,true),(0,true),(0,true),(0,true)) v h)
    (ha : v 0 0 = 1) : False := by
  have he := (f.read (a := fun _ => true) (by simp [FitsGate, names])
    (by intro x hx; rw [show x = 0 by omega]; exact ha)).2
  simp [Gate.holds,signal,spin] at he

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
