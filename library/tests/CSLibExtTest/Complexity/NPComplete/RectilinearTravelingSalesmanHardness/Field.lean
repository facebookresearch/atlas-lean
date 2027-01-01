/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Field

/-! # Enumerating a one-arm network -/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

private def g : Tile := ⟨(1, 2), 0, .n⟩
private def s : Tile := ⟨(1, 1), 2, .n⟩

private theorem single (i : Shape.n.Arm) : i = 0 := by decide +revert

example : rectilinearTravelingSalesmanDec (bitEncode (cloud (field [g] [s]))) = true := by
  have hp : pins [g] false = pins [s] true := by
    ext k
    constructor
    · rintro ⟨t, ht, i, rfl⟩
      obtain rfl := List.mem_singleton.mp ht
      rw [single i]
      exact ⟨_, List.mem_singleton_self _, 0, rfl⟩
    · rintro ⟨t, ht, i, rfl⟩
      obtain rfl := List.mem_singleton.mp ht
      rw [single i]
      exact ⟨_, List.mem_singleton_self _, 0, rfl⟩
  let _ : Subsingleton (Fin [g].length) := inferInstanceAs (Subsingleton (Fin 1))
  have hk : Linked [g].get := by
    constructor
    · intro v hv i j a b
      obtain rfl := Subsingleton.elim i j
      exact hv _ _ _
    · intro i j a b _ _ _
      obtain rfl := Subsingleton.elim i j
      have he : a = b := by
        have hi : i = ⟨0, by decide⟩ := Subsingleton.elim _ _
        subst i
        exact (single a).trans (single b).symm
      rw [he]
  apply (Field.tour_iff _ _ (by decide) (by decide) hp hk).mpr
  refine ⟨fun _ => true, fun t ht => ?_⟩
  obtain rfl := List.mem_singleton.mp ht
  exact ⟨0, rfl, fun i _ => single i⟩
