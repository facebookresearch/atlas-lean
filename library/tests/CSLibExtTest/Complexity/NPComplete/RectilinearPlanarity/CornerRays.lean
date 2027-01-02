/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.CornerRays

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example {q : Link → ℤ} {g : Tracks ⟨3, 3, by decide, by decide⟩ q}
    {l : List Foot} {f : ℤ × ℤ → ZMod 2} (h : g.Confined l 1 1) (hf : Stable l f) :
    Outside l f (f (g.p (0,0))) (g.p (2,2)) (g.last (north 2 1)) (g.last (east 1 2) + 2) :=
  (h.corners hf (by decide) (by decide) (by decide) (by decide)).2.2.1

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
