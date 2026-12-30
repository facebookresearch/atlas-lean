/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import CSLibExt.Complexity.NPComplete.OrientalHouse.MountTransfer

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse
open Block Net

-- The white corners account for exactly the cells outside region six.
example {A : Type} [DecidableEq A] (N : Net A) (i : OrientalHouseInstance) (S : Sewing)
    (mark : A × Track → S.White × Fin 4) (cut : S.White × Fin 4) (U : Point → ℕ × ℕ)
    (forest : S.seams.Forest) (rooted : S.seams.Rooted mark)
    (labels : Orbit.OrderLabels S.seams.contour mark N.circles)
    (free : ∀ j, cut ≠ mark j) (first : Stamp.rc (S.atCorner (S.seams.contour cut)) = i.1)
    (last : Stamp.rc (S.atCorner cut) = i.2.1)
    (read : ∀ x : Cell i, entry i x = U (pos x)) (plain : ∀ x, (U (S.atCorner x)).1 ≠ 6)
    (h : MountTransfer.Rectangles N i S mark U) (y : Cell i) :
    (entry i y).1 ≠ 6 ↔ pos y ∈ Set.range S.atCorner := by
  obtain ⟨E, -, -, -, white, spoke⟩ := MountTransfer.assemble N i S mark cut U forest rooted
    labels free first last read plain h
  rw [read]
  constructor
  · intro hy
    obtain ⟨x | j | j, rfl⟩ := E.cells.surjective y
    · exact ⟨x, (white x).symm⟩
    · exact (hy (spoke j).2.2.1).elim
    · exact (hy (spoke j).2.2.2).elim
  · rintro ⟨x, hx⟩
    rw [← hx]
    exact plain x
