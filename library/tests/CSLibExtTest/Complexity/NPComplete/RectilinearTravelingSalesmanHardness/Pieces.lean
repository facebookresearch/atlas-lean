/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Pieces

/-! # A tour across a seam -/

open Equiv Equiv.Perm MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

-- Two U-shaped paths in adjacent cells close at both ends.
private def pair : Bool → Piece
  | false => ⟨(0, 0), 0, Shape.n.bridge (0, 0), false⟩
  | true => ⟨(0, -1), 2, Shape.n.bridge (0, 3), false⟩

private theorem checked : Piece.Layout pair (· ≠ ·) where
  valid := by unfold Piece.Valid Fits; decide +kernel
  loopless := fun _ h => h rfl
  within := by
    intro i j hn he
    cases i <;> cases j <;> simp [pair] at hn he
  seam := by decide +kernel
  covered := by unfold Inside Piece.Join; decide +kernel

example (l : List Diamond) (hl : l.length = ∑ i, (pair i).size)
    (hm : ∀ i, ∀ x ∈ (pair i).path.points, place (pair i).cell (pair i).rot x ∈ l) :
    rectilinearTravelingSalesmanDec (bitEncode (cloud l)) = true := by
  apply (checked.cloud_iff (swap true false) 1 (by decide) l hl hm).mpr
  refine ⟨1, fun _ => .inl rfl, ?_⟩
  have he : ({true, false} : Set Bool) = Set.univ := Set.eq_univ_of_forall (by decide)
  rw [one_mul, ← he]
  exact isCycleOn_swap

-- In the reverse traversal the initial point is the local last point.
example : ({pair false with rev := true} : Piece).tip false = (pair false).tip true := rfl
