/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.FigureEightProductClasses

/-! # Importer checks for the marked circle and torus inclusions -/

noncomputable section
open PetalProduct CyclicWedgeCover Set CategoryTheory CategoryTheory.Limits ZeroObject
open AlgebraicTopology
local notation "T" => UnitAddCircle
local notation "W" => CyclicWedgeCover.base (0 : UnitAddCircle)
local notation "X" => T × W
local notation "Z" => AddCommGrpCat.of ℤ
local notation "H" => singularHomologyℤFunctor

example {Y : Type} [TopologicalSpace Y] (f g : C(T, Y)) (h : f 0 = g 0) :
    ∃! u : C(W, Y), (∀ c, u (petal false c) = f c) ∧ (∀ c, u (petal true c) = g c) := by
  simpa only [petal_false, petal_true] using
    (CyclicWedgeCover.base_gluing (0 : T) isClosed_singleton f g h)

example (t : T) : loop 0 t = (t, baseCircle 0 0) := by rw [loop_apply]; rfl
example (t : T) : loop 1 t = (0, baseCircle 0 t) := by rw [loop_apply]; rfl
example (t : T) : loop 2 t = (0, baseAttachment 0 t) := by rw [loop_apply]; rfl
example (s t : T) : sheet false (s, t) = (s, baseCircle 0 t) := by rw [sheet_apply, petal_false]
example (s t : T) : sheet true (s, t) = (s, baseAttachment 0 t) := by rw [sheet_apply, petal_true]
example (s t : T) : retractSheet false (sheet true (s, t)) = (s, 0) := by
  rw [sheet_apply, retractSheet_apply]; simp [read_on_petal]
example (s t : T) : retractSheet true (sheet true (s, t)) = (s, t) := by
  rw [sheet_apply, retractSheet_apply]; simp [read_on_petal]
example (w : W) : w ∈ cover.left ↔ w.val.2 ≠ ((-(1 / 2) : ℝ) : T) := mem_cover_left w
example (w : W) : w ∈ cover.right ↔ w.val.1 ≠ ((-(1 / 2) : ℝ) : T) := mem_cover_right w
example : PathConnectedSpace W := wedge_pathConnected
example : ContractibleSpace (cover.left ∩ cover.right : Set W) := overlap_contractible
example (n : ℕ) (hn : n ≠ 0) : biprod.inl ≫ (petalSum n hn).hom =
    (H n).map (TopCat.ofHom (petal false)) := petalSum_left _ _
example (n : ℕ) (hn : n ≠ 0) : biprod.inr ≫ (petalSum n hn).hom =
    (H n).map (TopCat.ofHom (petal true)) := petalSum_right _ _

example (t : T) : (circleSphere.hom t).down.val = Complex.orthonormalBasisOneI.repr
    ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) t : Circle) : ℂ) := circleSphere_read t
example (s t : T) : torusSwap (s, t) = (t, circleSphere.hom s) := torusSwap_apply _ _
example (z : singularHomologyℤ 2 (TopCat.of (T × T))) : torusOrientation.hom z =
    circleClass.hom ((biprod.snd : singularHomologyℤ 2 (TopCat.of T) ⊞
      singularHomologyℤ 1 (TopCat.of T) ⟶ singularHomologyℤ 1 (TopCat.of T))
      ((SphereProduct.singularSplitting Z 1 1).hom.app (TopCat.of T) ((H 2).map torusSwap z))) :=
  torusOrientation_read _

example : singularHomologyℤ 0 (TopCat.of X) ≅ Z := groups 0
example : singularHomologyℤ 1 (TopCat.of X) ≅ AddCommGrpCat.of (ℤ × ℤ × ℤ) := groups 1
example : singularHomologyℤ 2 (TopCat.of X) ≅ AddCommGrpCat.of (ℤ × ℤ) := groups 2
example (m : ℕ) : singularHomologyℤ (m + 3) (TopCat.of X) ≅ 0 := groups (m + 3)
example : groups 1 = markedOne.toAddCommGrpIso := groups_one
example : groups 2 = markedTwo.toAddCommGrpIso := groups_two

example (k : ℤ) : markedOne ((H 1).map (TopCat.ofHom (loop 0)) (circleClass.inv k)) =
    (k, 0, 0) := loop_basis 0 k
example (k : ℤ) : markedOne ((H 1).map (TopCat.ofHom (loop 1)) (circleClass.inv k)) =
    (0, k, 0) := loop_basis 1 k
example (k : ℤ) : markedOne ((H 1).map (TopCat.ofHom (loop 2)) (circleClass.inv k)) =
    (0, 0, k) := loop_basis 2 k
example (k : ℤ) : markedTwo ((H 2).map (TopCat.ofHom (sheet false)) (torusOrientation.inv k)) =
    (k, 0) := sheet_basis false k
example (k : ℤ) : markedTwo ((H 2).map (TopCat.ofHom (sheet true)) (torusOrientation.inv k)) =
    (0, k) := sheet_basis true k
example : markedTwo.symm (2, -1) =
    (H 2).map (TopCat.ofHom (sheet false)) (torusOrientation.inv 2) +
      (H 2).map (TopCat.ofHom (sheet true)) (torusOrientation.inv (-1)) := inverse_tori 2 (-1)
example : markedOne.symm (-2, 3, 1) = (H 1).map (TopCat.ofHom (loop 0)) (circleClass.inv (-2)) +
    (H 1).map (TopCat.ofHom (loop 1)) (circleClass.inv 3) +
    (H 1).map (TopCat.ofHom (loop 2)) (circleClass.inv 1) := inverse_loops (-2) 3 1
example (z : singularHomologyℤ 2 (TopCat.of X)) : (markedTwo z).2 =
    torusOrientation.hom ((H 2).map (TopCat.ofHom (retractSheet true)) z) :=
  congrArg Prod.snd (sheet_coordinates z)
example (z : singularHomologyℤ 1 (TopCat.of X)) : (markedOne z).2.1 =
    circleClass.hom ((H 1).map (TopCat.ofHom (projectLoop 1)) z) :=
  congrArg (fun w : ℤ × ℤ × ℤ ↦ w.2.1) (loop_coordinates z)
