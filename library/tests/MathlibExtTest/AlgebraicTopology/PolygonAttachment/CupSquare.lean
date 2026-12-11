/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.PolygonAttachment.CupSquare

/-! # Cup squares and changes of representatives in the polygonal attachment -/

open AlgebraicTopology.PolygonAttachment CategoryTheory
open scoped Simplicial

noncomputable section

-- The last long radial edge wraps around. This is an identification in the semisimplicial set,
-- not an equality imposed on cohomology classes.
example : (model 4).δ (n := 1) 1 (3 : ZMod 4) = some (0 : ZMod 4) ∧
    (model 4).δ (n := 1) 0 (3 : ZMod 4) = none := by
  change face 4 3 1 = some 0 ∧ face 4 3 0 = none
  rw [face_one, face_zero]
  decide

-- On the digon the square is a generator, not zero. On the triangle the representative
-- still takes value one on a triangle, but its class vanishes.
example : cup 2 (alpha 2) (alpha 2) = beta 2 ∧ beta 2 ≠ 0 := by
  constructor
  · simpa [show Even 2 from ⟨1, rfl⟩] using cup_square 2
  · intro h
    have he := congrArg (secondCoordinate 2) h
    rw [secondCoordinate_beta, map_zero] at he
    exact (by decide : (1 : ZMod 2) ≠ 0) he

example : triangleCup 3 (standard 3 1).val (standard 3 1).val 1 = 1 ∧
    class₂ 3 (triangleCup 3 (standard 3 1).val (standard 3 1).val) = 0 := by
  refine ⟨by decide, ?_⟩
  rw [← cup_class]
  exact (cup_square 3).trans (ite_eq_right (by decide))

private def offset : Bool → ZMod 4 := fun b => if b then 1 else 0

-- Shift the potential at the rim. The cochain products in opposite orders differ on
-- the zeroth triangle; the cohomology products agree and have coordinate two mod four.
example :
    let u := standard 4 1
    let v := u + toCycles 4 offset
    class₁ 4 v = alpha 4 ∧ triangleCup 4 u.val v.val 0 = 0 ∧ triangleCup 4 v.val u.val 0 = 1 ∧
      secondCoordinate 4 (cup 4 (class₁ 4 v) (class₁ 4 u)) = 2 ∧
      addOrderOf (cup 4 (class₁ 4 u) (class₁ 4 v)) = 2 := by
  intro u v
  have h : class₁ 4 v = alpha 4 := by
    apply (firstCoordinate 4).injective
    rw [firstCoordinate_class, firstCoordinate_alpha]
    rfl
  refine ⟨h, by decide, by decide, ?_, ?_⟩
  · rw [h]
    change secondCoordinate 4 (cup 4 (alpha 4) (alpha 4)) = 2
    rw [cup_square, ite_eq_left (by decide), map_nsmul, secondCoordinate_beta]
    decide
  · rw [h]
    exact cup_square_order 4 (by decide)
