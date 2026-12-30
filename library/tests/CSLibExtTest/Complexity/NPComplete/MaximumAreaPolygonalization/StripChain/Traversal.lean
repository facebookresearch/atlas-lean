/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.StripChain.Traversal

/-!
# Reversal at bends and corners
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization Layout Layout.StripChain

example (m : ℕ) (hm : 1000 ≤ m) (he : Estimates m (scale m))
    (hs : ∀ a ∈ [⟨0, (-1, 0), (0, 0), 1⟩, ⟨1, (0, 1), (1, 1), -1⟩],
      Small m ⟨(1, 1), a⟩) :
    Across m (1, 1) [⟨0, (-1, 0), (0, 0), 1⟩, ⟨1, (0, 1), (1, 1), -1⟩] (0, 1) (-1, 0) :=
  (bend (x := (1, 1)) (r := (-1, 0)) (u := (0, 1)) hm he (by decide) (by decide) hs).symm

example (m : ℕ) (hm : 1000 ≤ m) (he : Estimates m (scale m))
    (hs : ∀ a ∈ [⟨0, (-1, -1), (0, 0), -1⟩, ⟨1, (1, 0), (6, 1), -1⟩,
      ⟨2, (0, 1), (3, 2), 1⟩], Small m ⟨(1, 1), a⟩) :
    let ps : List Port := [⟨0, (-1, -1), (0, 0), -1⟩, ⟨1, (1, 0), (6, 1), -1⟩,
      ⟨2, (0, 1), (3, 2), 1⟩]
    Across m (1, 1) ps (1, 0) (-1, -1) ∧ Across m (1, 1) ps (-1, -1) (0, 1) := by
  have h := corner (x := (1, 1)) (r := (-1, -1)) (u := (1, 0)) (v := (0, 1))
    hm he (by decide) (by decide) (by decide) (by decide) hs
  exact ⟨h.1.symm, h.2⟩
