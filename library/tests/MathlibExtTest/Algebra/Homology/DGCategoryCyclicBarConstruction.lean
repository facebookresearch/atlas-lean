/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCategoryCyclicBarConstruction

/-! # Low-degree checks for the all-object cyclic bar -/

open CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u
variable {k : Type u} [Field k] (C : DGCat k)

-- Three successive Koszul rotations fix every degree-two bar summand.
example : rotation C 2 ≫ rotation C 2 ≫ rotation C 2 = 𝟙 _ := by
  simpa only [rotationPower, Category.id_comp, Category.assoc] using
    (dg_category_cyclic_bar k C).rotation_order 2

-- The closing face in degree one really swaps the two Hom factors before composition.
example : (dg_category_cyclic_bar k C).simplicial.δ (Fin.last 1) ≫
    ((dg_category_cyclic_bar k C).termIso 0).hom =
    ((dg_category_cyclic_bar k C).termIso 1).hom ≫ rotation C 1 ≫ headFace C 0 := by
  rw [(dg_category_cyclic_bar k C).face_eq]
  change _ ≫ rotationPower C 1 1 ≫ headFace C 0 ≫ rotationPower C 0 0 = _
  simp only [rotationPower, Category.id_comp, Category.comp_id]

-- In degree zero, the ordinary degeneracy moves the inserted identity past the loop.
example : (dg_category_cyclic_bar k C).simplicial.σ (0 : Fin 1) ≫
    ((dg_category_cyclic_bar k C).termIso 1).hom =
    ((dg_category_cyclic_bar k C).termIso 0).hom ≫ extraDegeneracy C 0 ≫ rotation C 1 := by
  rw [(dg_category_cyclic_bar k C).degeneracy_eq]
  change _ ≫ rotationPower C 0 0 ≫ extraDegeneracy C 0 ≫ rotationPower C 1 1 = _
  simp only [rotationPower, Category.id_comp]
