/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Patch

open MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Patch Zone

-- Only a literal tap gives the upper switch an extra contact on the west wire.
example (b : Bool) :
    (∃ a ∈ piece ⟨.down, b, false, false⟩ west, near (hole .upper (true, false)) a) ↔ b := by
  cases b <;> decide +kernel

-- A neighbor of a corner of the guard cannot join two different guards.
example {m : Mode} {g k : Guard} {a q b : Loc} (ha : a ∈ piece m (lock g))
    (hq : near a q) (hb : b ∈ piece m (lock k)) (hc : near q b) : k = g :=
  lock_contact_iff.mp (read_contacts m g _ a ha q (near_iff.mp hq) b hb hc)
