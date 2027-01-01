/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Ribbon

/-! # Singleton and wraparound links of signed triples -/

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic

example : (Triples.mk 1 (fun i => (i, false))).mate 2 = 0 := by
  let t := Triples.mk 1 (fun i => (i, false))
  refine (Triples.mate_iff (t := t) (by decide)).mpr (.inl ⟨0, by decide, 0, by decide,
    ⟨rfl, ?_⟩, rfl, rfl⟩)
  intro k _ hk
  change 0 = k at hk
  rw [← hk]

example : (Triples.mk 1 (fun i => (0, decide (i = 2)))).mate 4 = 0 := by
  let t := Triples.mk 1 (fun i => (0, decide (i = 2)))
  refine (Triples.mate_iff (t := t) (by decide)).mpr (.inl ⟨2, by decide, 0, by decide,
    ⟨rfl, ?_⟩, rfl, rfl⟩)
  intro k hk _
  change k < 3 at hk
  unfold Triples.rank
  split_ifs <;> omega
