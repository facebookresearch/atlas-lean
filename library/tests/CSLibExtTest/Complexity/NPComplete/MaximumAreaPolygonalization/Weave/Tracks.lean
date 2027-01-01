/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Weave.Tracks

/-!
# A direct joint and a two-point pin extension
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes

private def direct : Cable :=
  ⟨⟨(0, 0), .east⟩, .five 2, [], ⟨(-1, 0), .west⟩, .pin⟩

example (v : Z) :
    (direct.track v 5).getLast? = some (direct.stop.put v (1500, -1000)) := by
  have h : Fits direct.fromArm direct.toArm direct.runs := by decide +kernel
  exact (Cable.track_spec h (m := ↑direct.stamps) (fun _ => Multiset.mem_coe.mpr) v 5).2.1

example (v : Z) :
    (direct.track v 1 ++ [direct.stop.put v (direct.dst.join 0)]).IsChain
      (Ink ↑direct.stamps v) := by
  have h : Fits direct.fromArm direct.toArm direct.runs := by decide +kernel
  have hl : (⟨direct.stop, .last direct.dst⟩ : Stamp) ∈ (↑direct.stamps : Multiset Stamp) :=
    Multiset.mem_coe.mpr (by simp [Cable.stamps])
  apply (Cable.track_spec h (fun _ => Multiset.mem_coe.mpr) v 1).2.2
  rw [← List.map_singleton (f := direct.stop.put v), ← List.map_append]
  apply (List.isChain_map _).mpr
  exact direct.dst.test.1.imp fun _ _ hseg => Stamp.draw hl hseg

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes
