/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.TapRows

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : tapWeight (3,false) 0 0 = 2 := rfl
example : tapWeight (3,true) 0 0 = 0 := rfl
example : tapH (fun _ => true) (3,false) 4 1 = -2 := by decide
example : tapV (fun _ => true) (3,false) 3 3 = 1 := by decide

example (v : ℤ) (h : v.natAbs = 1) : v = v ∧ (2 : ℤ) = 2 :=
  cross_cell (h := 2) (k := 2) h h (by decide) rfl rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
