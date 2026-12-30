/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.BoxTracks

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Mesh

example {m : Mesh} {p : Plot Label} (h : m.Draws (fun _ => 0) p) :
    ∃ q, m.Balanced q ∧ ∀ e ∈ m.links, (q e).natAbs = 0 :=
  h.sign ⟨by simp, by simp⟩

example (m : Mesh) : ¬m.Padded (fun _ => 1) := by
  intro h
  have he := h.blank (east 0 0) (mem_east.mpr ⟨m.wide, Nat.zero_le _⟩) (by simp [east])
  contradiction

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
