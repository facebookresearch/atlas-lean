/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Framing.Frame

/-!
# The root pair and coverage by labels
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing

variable {ι : Type} {d : Drawing} {s : ι → Site} {adj : ι → ι → Prop} {r : ι}

example [Fintype ι] (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) (i : ι) :
    ∃ (lab : ℝ × ℝ → ι) (mate : ℝ × ℝ → ℝ × ℝ),
      lab Anchors.B = r ∧ mate Anchors.B = (anchors h he).A ∧
      ∃ x ∈ Anchors.B :: (anchors h he).A :: ordinary d, lab x = i := by
  obtain ⟨lab, mate, hl, hc, _, hm⟩ := labelled h he
  refine ⟨lab, mate, ?_, hm.2, hc.cover i⟩
  rw [← hc.shared Anchors.B List.mem_cons_self, hm.2, hl]

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing
