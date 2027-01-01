/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Transduction.Coordinates

/-!
# Signed quotients and the first perturbation
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Transduction

example (a : ℤ) : rounded a 0 = 0 := by simp [rounded]

example : rounded 2 (-3) = -341 := by decide

example : PolyInt (fun n : ℕ => rounded (n : ℤ) (2 - (n : ℤ))) :=
  (PolyInt.cast .id).round ((PolyInt.const 2).sub (.cast .id))

example : PolyPoint (fun n : ℕ => coarse n ((n : ℤ), -2)) :=
  PolyPoint.coarseTime (x := fun n : ℕ => ((n : ℤ), -2)) ⟨.cast .id, .const _⟩ .id

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Transduction
