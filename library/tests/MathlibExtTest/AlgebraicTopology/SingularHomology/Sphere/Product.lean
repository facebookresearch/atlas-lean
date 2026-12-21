/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Product
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open CategoryTheory Limits MonoidalCategory AlgebraicTopology SphereProduct
open scoped MonoidalCategory

noncomputable section

private abbrev G := AddCommGrpCat.of (ZMod 6)
private abbrev H (n : ℕ) := (singularHomologyFunctor.{0} AddCommGrpCat.{0} n).obj G
private abbrev S := TopCat.sphere.{0} 2
private abbrev pt := TopCat.of PUnit.{1}
private def fold : S ⟶ S := TopCat.isTerminalPUnit.from S ≫ TopCat.sphereBasepoint 2
private def axes : (H 2).obj (S ⊗ S) ≅ G ⊞ G :=
  (singularSplitting G 2 0).app S ≪≫
    biprod.mapIso (sphereHomologyDiagonalIso G 2 (by decide))
      (spherePositiveH0Iso.{0} G 2 (by decide))

-- Collapsing the first two-sphere kills its degree-two coordinate and preserves the other
-- one. This checks a nonidentity endomorphism, not just the isomorphism type of a group.
set_option backward.isDefEq.respectTransparency false in
private lemma on_axes : (H 2).map (fold ▷ S) ≫ axes.hom =
    axes.hom ≫ biprod.map (0 : G ⟶ G) (𝟙 G) := by
  let a := sphereHomologyDiagonalIso G 2 (by decide)
  let b := spherePositiveH0Iso.{0} G 2 (by decide)
  let e := singularSplitting G 2 0
  have hz : (H 2).map fold = 0 := by
    have h := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat 2 G pt
      (by decide)
    rw [fold, Functor.map_comp, h.eq_of_tgt ((H 2).map (TopCat.isTerminalPUnit.from S)) 0,
      zero_comp]
  have hi : (H 0).map fold = 𝟙 _ := by
    apply (cancel_mono b.hom).mp
    rw [Category.id_comp]; exact TopCat.singularHomologyMap_comp_singularHomology₀ε fold G
  have he := e.hom.naturality fold
  change (H 2).map (fold ▷ S) ≫ e.hom.app S =
    e.hom.app S ≫ biprod.map ((H 2).map fold) ((H 0).map fold) at he
  change _ ≫ e.hom.app S ≫ biprod.map a.hom b.hom = (e.hom.app S ≫ _) ≫ _
  rw [← Category.assoc, he, hz, hi, Category.assoc, Category.assoc]; congr 1
  apply biprod.hom_ext <;> simp [a, b]

-- In particular the class with markings (2,3) is sent to (0,3) over the nonfield ℤ/6.
example :
    let mark : G ⟶ G ⊞ G := biprod.lift (2 • 𝟙 G) (3 • 𝟙 G)
    (mark ≫ axes.inv ≫ (H 2).map (fold ▷ S) ≫ axes.hom ≫ biprod.fst) 1 = 0 ∧
      (mark ≫ axes.inv ≫ (H 2).map (fold ▷ S) ≫ axes.hom ≫ biprod.snd) 1 = 3 := by
  intro mark
  rw [← Category.assoc ((H 2).map _), on_axes, Category.assoc, axes.inv_hom_id_assoc,
    ← Category.assoc ((H 2).map _), on_axes, Category.assoc, axes.inv_hom_id_assoc]
  constructor <;> simp [mark]

private lemma difference_axis {A B : AddCommGrpCat} (e : B ≅ A ⊞ A) (u v : A ⟶ B)
    (hu : u ≫ e.hom = biprod.inl) (hv₁ : v ≫ e.hom ≫ biprod.fst = 𝟙 A)
    (hv₂ : v ≫ e.hom ≫ biprod.snd = 𝟙 A) : (v - u) ≫ e.hom = biprod.inr := by
  rw [Preadditive.sub_comp, hu]; apply biprod.hom_ext
  · rw [Preadditive.sub_comp, Category.assoc, hv₁, biprod.inl_fst, biprod.inr_fst, sub_self]
  · rw [Preadditive.sub_comp, Category.assoc, hv₂, biprod.inl_snd, sub_zero, biprod.inr_snd]

-- At k=0, south minus north is the inverse image of the shifted axis, even in degree zero.
set_option backward.isDefEq.respectTransparency false in
example (X : TopCat.{0}) :
    let E := singularHomologyIntData.{0} AddCommGrpCat.{0} G
    let e := (splitting E 0 0).app X
    let north := (ρ_ X).inv ≫ X ◁ TopCat.sphereBasepoint 0
    let south : X ⟶ X ⊗ TopCat.sphere.{0} 0 := (ρ_ X).inv ≫ X ◁ TopCat.ofHom
      (ContinuousMap.const PUnit.{1} (ULift.up.{0, 0} (southPt 0)))
    ((E.H 0).map south - (E.H 0).map north) ≫ e.hom = biprod.inr := by
  intro E e north south
  have hn : (E.H 0).map north ≫ e.hom = biprod.inl := by
    exact (e.eq_comp_inv).mp (inl_splitting_inv X E 0 0).symm
  refine difference_axis (A := (E.H 0).obj X) e _ _ hn ?_ (south_zero_snd X E 0)
  have h₁ := splitting_fst X E 0 0
  calc
    _ = (E.H 0).map south ≫ (E.H 0).map (CartesianMonoidalCategory.fst X _) :=
      congrArg ((E.H 0).map south ≫ ·) h₁
    _ = (E.H 0).map (𝟙 X) := ((E.H 0).map_comp _ _).symm
    _ = _ := (E.H 0).map_id X

-- Below the sphere dimension no H₀ summand is introduced by truncated subtraction on ℕ.
example : (H 1).obj (TopCat.sphere.{0} 1 ⊗ TopCat.sphere 4) ≅ G := by
  let p := CartesianMonoidalCategory.fst (TopCat.sphere.{0} 1) (TopCat.sphere 4)
  let _ := isIso_projection_of_lt (TopCat.sphere.{0} 1) G (show 1 < 4 by decide)
  exact asIso ((H 1).map p) ≪≫ sphereHomologyDiagonalIso G 1 (by decide)

end
