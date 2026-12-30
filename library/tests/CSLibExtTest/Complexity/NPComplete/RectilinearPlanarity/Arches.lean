/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Arches

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example (a : ℕ → Bool) (x y : ℕ) :
    wireV 4 [] a x y + wireH 4 [] a x y = wireV 4 [] a x (y + 1) + wireH 4 [] a (x + 1) y :=
  wire_conserve (by simp [Bounded]) (by simp) _ _

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
