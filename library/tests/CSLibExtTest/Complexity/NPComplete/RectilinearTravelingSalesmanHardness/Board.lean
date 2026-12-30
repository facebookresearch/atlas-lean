/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Board

/-! # A board with one constraint and one signal -/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

private def unary (p : Cell) (d : Fin 4) : Panels Unit Unit where
  tile := fun _ => ⟨p, d, .n⟩
  unique := Function.injective_of_subsingleton _
  label := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨(), 0⟩
    left_inv := by
      rintro ⟨⟨⟩, j⟩
      have he : j = (0 : Shape.n.Arm) := Fin.ext (by
        have ht : j.val < 1 := j.isLt
        change j.val = 0
        omega)
      subst j
      rfl
    right_inv := by intro; rfl }

private abbrev g := unary (0, 0) 0
private abbrev s := unary (0, -1) 2

private theorem joins : Facing g s where
  apart := by decide
  match_arm := by decide

example : ¬Facing g (unary (0, -1) 0) := by
  intro h
  exact (by decide : (0 : Fin 4) ≠ 2) (h.match_arm ()).2

example (l : List Diamond) (hl : l.length = ∑ i, (Facing.parts g s i).size)
    (hm : ∀ i, ∀ x ∈ (Facing.parts g s i).path.points,
      place (Facing.parts g s i).cell (Facing.parts g s i).rot x ∈ l) :
    rectilinearTravelingSalesmanDec (bitEncode (cloud l)) = true := by
  apply (Passage.tour_iff_assignment g.order s.order (fun _ => .inl rfl)
    (fun r _ _ _ _ => r.refl _) (fun _ _ _ _ _ => rfl) _ joins.layout l hl hm).mpr
  exact ⟨fun _ => True, fun _ => Iff.rfl, fun i =>
    ⟨i, ⟨.rfl, trivial⟩, fun _ _ => Subsingleton.elim _ _⟩⟩
