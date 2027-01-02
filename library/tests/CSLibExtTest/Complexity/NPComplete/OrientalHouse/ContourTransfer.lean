/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import CSLibExt.Complexity.NPComplete.OrientalHouse.ContourTransfer

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- The labels certify actual first returns, including excursions through unmarked blocks.
example {B J K : Type} [Finite B] (s : Seams B) (mark : J → B × Fin 4) (order : Equiv.Perm J)
    (c : Seams B) (active : B → Prop) (stub : K → B × Fin 4) (mate hop : K → K)
    (tag : J → K) (rank : B → ℕ)
    (h : ContourTransfer.Joined s mark order c active stub mate hop tag rank) (j : J) :
    Orbit.ToMark s.contour mark (order j) (s.contour (mark j)) := by
  obtain ⟨forest, rooted, ⟨labels⟩⟩ :=
    ContourTransfer.glue s mark order c active stub mate hop tag rank h
  exact labels.paths (s.reaches forest rooted) j
