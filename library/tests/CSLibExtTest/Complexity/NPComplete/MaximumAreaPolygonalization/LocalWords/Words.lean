/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.LocalWords.Words

/-!
# Pin tracks and matching wire data in two cells
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets.LocalWords

-- Track five includes both extra lead vertices at the west pin.
example :
    let c := border (flags [] ((0, 0) : Positions.Box 1 1)) (.west true)
    (transport (1, -1) c).track (7, 11) 5 =
      (c.track 0 5).map (((-19993, -19989) : Z) + ·) := by
  intro c
  exact track_transport (1, -1) (7, 11) 5 c

private abbrev upper : Positions.Box 4 1 := (1, 0)
private abbrev lower : Positions.Box 4 1 := (2, 0)

-- Align two west pins. For each contact, the interior lists coincide,
-- as do the preceding and following polygon neighbors.
example (q : Switch.Kind) :
    let g := diagram 4 1 []
    let p := (Lanes.Cable.bundles 0 route).paths g
    let r := (Lanes.Cable.bundles (0, 2280000) route).paths g
    let t : Token (flags [] upper) := .inr ⟨.west true, by decide⟩
    let i := (q, lineAt [] upper t)
    let j := (q, lineAt [] lower t)
    p.mid i = r.mid j ∧
      p.second ((Medial.advance g).symm i) = r.second ((Medial.advance g).symm j) ∧
      p.first (Medial.advance g (g.disk i)) = r.first (Medial.advance g (g.disk j)) := by
  intro g p r t i j
  obtain ⟨_, hp, _, _, ha, hb, _⟩ := table_spec [] upper t q 0
  obtain ⟨_, hr, _, _, hc, hd, _⟩ := table_spec [] lower t q (0, 2280000)
  exact ⟨hp.trans hr.symm, ha.trans hc.symm, hb.trans hd.symm⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets.LocalWords
