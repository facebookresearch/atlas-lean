/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Grid

/-! # Closing the grid boundaries -/

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic

example {t : Triples} {c : ℕ} (hc : c < t.width) :
    t.layout.dest (t.block 0 c) 3 = (c / 6, tip (c % 6)) :=
  (Triples.Seam.base (t := t) c hc).spec.2.2.2.2.2.2.2.2

example {t : Triples} {r c : ℕ} (hr : r < t.width) (hc : c < t.width)
    (hlast : c + 1 = t.width) : ¬(t.cell r c).east < 12 := by
  have hm : t.mate r < t.width := (Triples.mate_spec (t := t) hr).1
  rw [(Triples.active hr hc).2.2.2]
  omega
