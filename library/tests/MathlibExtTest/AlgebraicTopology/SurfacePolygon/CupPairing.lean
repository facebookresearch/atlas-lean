/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SurfacePolygon.CupPairing

/-! # Signs, mixed handles and choices of representative in the surface cup pairing -/

open AlgebraicTopology.SurfacePolygon

noncomputable section

-- The negatively oriented last triangle of the last handle returns to the first ray.
example : edges ((model 2).δ 2 (triangles.symm ((1, 3) : Triangle 2))) = .ray 0 0 ∧
    edges ((model 2).δ 0 (triangles.symm ((1, 3) : Triangle 2))) = .b 1 := by
  rw [triangle_face, triangle_face]
  change Edge.ray (finRotate 2 (Fin.last 1)) 0 = _ ∧ Edge.b (1 : Fin 2) = _
  rw [finRotate_last]
  exact ⟨rfl, rfl⟩

-- On a torus the two orders give opposite, nonzero orientation coordinates.
example : orientationCoordinate 1 (cup 1 (alpha 1 0) (beta 1 0)) = 1 ∧
    orientationCoordinate 1 (cup 1 (beta 1 0) (alpha 1 0)) = -1 := by
  obtain ⟨h, h', _, _⟩ := cup_basis 1 0 0
  simp [h, h', orientation]

private def p : Periods 2 := (![2, -1], ![3, 4])
private def q : Periods 2 := (![5, 7], ![-2, 1])
private def shift : Bool → ℤ := fun b => if b then 1 else 0

-- The two handles contribute -19 and -29. A vertex coboundary changes the cup cochain
-- on one triangle by 5, but the cohomology class still has coordinate -48.
example :
    let u := normalized 2 p
    let v := normalized 2 q
    let u' := u + (show Cocycles 2 from (cochains 2).abToCycles shift)
    triangleCup 2 u.val v.val (0, 0) = 0 ∧ triangleCup 2 u'.val v.val (0, 0) = 5 ∧
      classOne 2 u' = classOne 2 u ∧
      orientationCoordinate 2 (cup 2 (classOne 2 u') (classOne 2 v)) = -48 := by
  intro u v u'
  have h : classOne 2 u' = classOne 2 u := by
    apply (firstCoordinate 2).injective
    rw [firstCoordinate_class, firstCoordinate_class]
    apply Prod.ext <;> funext i <;> change _ + ((1 : ℤ) - 1) = _ <;> rw [sub_self, add_zero]
  refine ⟨by decide, by decide, h, ?_⟩
  rw [h, cup_coordinate, firstCoordinate_class, firstCoordinate_class, Fin.sum_univ_two]
  decide
