/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Cable

/-!
# Following a turned bundle to a pin
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
open Lanes

private def pin : Cable :=
  ⟨⟨(0, 0), .east⟩, .five 2,
    [⟨⟨(-1, 0), .south⟩, .bend, false⟩],
    ⟨(-1, 1), .north⟩, .pin⟩

example : Fits pin.fromArm pin.toArm pin.runs := by decide +kernel

example : (pin.track (0, 0) 5).length = 5 := by decide +kernel

example (v : Z) : (pin.track v 2).IsChain (Ink (↑pin.stamps) v) := by
  have h : Fits pin.fromArm pin.toArm pin.runs := by decide +kernel
  have hm (a : Run) (ha : a ∈ pin.runs) : a.stamp ∈ (↑pin.stamps : Multiset Stamp) := by
    exact Multiset.mem_coe.mpr (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map_of_mem ha)))
  simpa [Cable.track, show pin.dst.extra 2 = [] by rfl] using (h.chain hm v 2).1
