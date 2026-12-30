/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.GateFlow

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example (c : ℕ) (g : Gate) (hg : FitsGate c g) (a : ℕ → Bool) :
    gateH c g a c 10 = 2 * signal a g.2.2.2 := by rw [hg.exit]; rfl

example (c : ℕ) (g : Gate) (hg : FitsGate c g) (a : ℕ → Bool) :
    gateH c g a c 3 = 0 := by rw [hg.exit]; rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
