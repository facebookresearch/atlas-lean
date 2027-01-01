/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.LocalWords.Joins

/-!
# Equal local flags at adjacent cells
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets.LocalWords

private abbrev leftCell : Positions.Box 1 4 := (0, 1)
private abbrev rightCell : Positions.Box 1 4 := (0, 2)

-- The same relative cable gives the disk successors across two east seams.
example :
    let t : Token (flags [] leftCell) := .inr ⟨.east false, by decide⟩
    let g := diagram 1 4 []
    ∃ c, route (g.t (lineAt [] leftCell t)) = transport (0, 124) c ∧
      route (g.t (lineAt [] rightCell t)) = transport (0, 248) c := by
  obtain ⟨f, h⟩ := local_cables
  intro t g
  exact ⟨(f _ t).2.2, (h 1 4 [] leftCell t).2.2, (h 1 4 [] rightCell t).2.2⟩

-- A switch step from the outer outgoing arm uses the same local route
-- at the two cells, for any position on a variable cycle.
example (x : Positions.Place) :
    let t : Token (flags [] leftCell) := .inl (x, 1)
    let g := diagram 1 4 []
    ∃ c, route (g.s (lineAt [] leftCell t)) = transport (0, 124) c ∧
      route (g.s (lineAt [] rightCell t)) = transport (0, 248) c := by
  obtain ⟨f, h⟩ := local_cables
  intro t g
  exact ⟨(f _ t).2.1, (h 1 4 [] leftCell t).2.1, (h 1 4 [] rightCell t).2.1⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets.LocalWords
