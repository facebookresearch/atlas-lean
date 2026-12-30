/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Cable
import Mathlib.Data.List.Chain

/-!
# The ends of a cable track

The disk lead includes the last joint of the trail. Splice there to
continue an ink chain through any extra points of the lead.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes

/-- For a fitting cable whose stamps belong to a chart, each translated
track starts at the sending joint and ends at the tip of the disk lead.
If the placed lead followed by a list is a chain in the chart, the
entire track followed by that list is a chain there. -/
public theorem Cable.track_spec {a : Cable} {m : Multiset Stamp}
    (h : Fits a.fromArm a.toArm a.runs) (hm : ∀ b ∈ a.stamps, b ∈ m)
    (v : Z) (i : Fin 6) :
    (a.track v i).head? = some (a.start.put v (a.src.mouth.send i)) ∧
    (a.track v i).getLast? = some (a.stop.put v (a.dst.tip i)) ∧
    ∀ t : List Z, ((a.dst.lead i).map (a.stop.put v) ++ t).IsChain (Ink m v) →
      (a.track v i ++ t).IsChain (Ink m v) := by
  have hr (r : Run) (hr : r ∈ a.runs) : r.stamp ∈ m :=
    hm _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hr)))
  obtain ⟨hc, w, hw⟩ := h.chain hr v i
  refine ⟨?_, ?_, ?_⟩
  · unfold track
    cases a.runs <;> rfl
  · rw [track, hw, List.append_assoc]
    change (w ++ (a.dst.lead i).map (a.stop.put v)).getLast? = _
    rw [List.getLast?_append_of_ne_nil _ (by simp [Sink.lead]), List.getLast?_map,
      Sink.tip, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp [Sink.lead])]
    rfl
  · intro t ht
    rw [hw] at hc
    rw [track, hw, List.append_assoc, List.append_assoc, List.singleton_append]
    exact List.isChain_split.mpr ⟨hc, ht⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes
