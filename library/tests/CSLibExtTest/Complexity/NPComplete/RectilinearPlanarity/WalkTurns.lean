/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.WalkTurns

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity


example (f : ℤ × ℤ → ZMod 2) (h : ∀ p, f p = 0) : Outside [] f 0 (1, 1) 0 1 :=
  fun _ _ _ => ⟨by simp, h _⟩

example : ¬ Outside [⟨(1, 0), 3, 0⟩] (fun _ => 0) 0 (0, 0) 0 1 := by
  intro h
  exact (h 0 (by decide) (by decide)).1 (List.mem_cons_self)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
