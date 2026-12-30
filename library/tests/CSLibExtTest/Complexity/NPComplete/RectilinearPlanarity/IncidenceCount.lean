/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.IncidenceCount

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example {F : Multiset (List Step)} {V : Finset ℕ} (hf : ∀ l ∈ F, Face l)
    (ho : (F.map exteriorMark).sum = 1) (hr : (darts F).map Dart.rev = darts F)
    (he : 2 * V.card + 2 * F.card = (darts F).card + 4)
    (hv : ∀ v ∈ V, ∃ d ∈ darts F, d.src = v) : ((steps F).bind Step.sectors).Nodup := by
  rw [quadrant_partition hf ho hr he hv]
  exact quadrants_nodup V

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
