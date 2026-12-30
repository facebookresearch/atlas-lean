/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.RelativeIntervalRealization.Cells

open CategoryTheory SSet.IntervalRealization
open scoped unitInterval

-- The prism on a point has exactly one cell and a unique preimage at each time.
example (x : Point 0) (t : I) :
    ∃! p : Point 1, project 0 ⟨0, p⟩ = (x, t) := by
  obtain ⟨⟨k, p⟩, hp⟩ := (project_quotient 0).surjective (x, t)
  obtain rfl : k = 0 := by omega
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  exact cell_injective 0 (congrArg Prod.fst (hq.trans hp.symm))
    (congrArg Prod.snd (hq.trans hp.symm))
