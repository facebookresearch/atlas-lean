/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.PathFlow

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example {V : Finset ℕ} {F : Multiset (List Step)} {e d : Dart} (h : Disk V F)
    (hr : Rectangular F) (he : e ∈ sides F) (hd : d ∈ sides F) (hx : d.src = e.dst)
    (hy : d.dst = e.src) : d.dir = e.dir + 2 := by
  by_contra hn
  exact h.no_return hr he (.single ⟨d, hd, hx, hy, hn⟩)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
