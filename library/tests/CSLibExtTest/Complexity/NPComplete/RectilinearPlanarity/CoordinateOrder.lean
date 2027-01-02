/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.CoordinateOrder

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : Goes (9, 3) (4, 3) 2 :=
  Goes.rev (i := 0) ⟨by decide, rfl⟩

example (p : Placement) (a b : ℕ) (h : Fits p ⟨a, 3, b⟩) : (p b).2 < (p a).2 :=
  (show Goes (p a) (p b) 3 from h).2

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
