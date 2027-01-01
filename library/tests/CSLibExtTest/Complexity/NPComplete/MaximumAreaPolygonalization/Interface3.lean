/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Geometric
import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Interface
import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Interface2
import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Interface3

/-!
# A spanning path gives rails on a single cell
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
open Layout

open Boundary Streets

example (b : List Bool) (hp : Spans (adjacent 1 1 b) (terminal 1 1 b)) :
    let d := draw table 1 1 b
    ∃ ps, (rails ps).Perm (ordinary d) ∧
      cost (((0 : ℝ), (rise d : ℝ)), Anchors.B) ps ≤ (budget d : ℝ) := by
  have h := board 1 1 b
  have he := gaps _ h.large
  obtain ⟨ps, hperm, _, hc⟩ := h.strips he (h.small he) clear
    (fun i a c eq => (at_corner i a c eq).1) (second_terminal 1 1 b)
    (fun i a c eq => (at_corner i a c eq).2) hp
  exact ⟨ps, hperm, hc⟩
