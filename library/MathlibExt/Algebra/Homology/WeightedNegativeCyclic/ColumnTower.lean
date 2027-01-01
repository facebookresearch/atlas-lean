/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnMaps
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# The actual inverse tower of finite negative columns

The tower indexed by ℕᵒᵖ has width-k finite-column complexes, including
the empty width zero. Its bonding maps forget higher columns and commute
with the actual mixed differential. Full negative products give the
explicit projection cone. Normalized coefficient maps give actual maps
of these towers, compatible with the same projection cones.

Only ordinary complexes, their maps and a limit cone are used. No
homology-limit, Milnor, periodic or completion outcome is an input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnTower

variable {R : Type u} [CommRing R] {G : GradedMixed R} {p : ℤ}
    (M : NegativeCyclicModel G p)

/-- The actual inverse tower of finite negative-column cochain complexes. -/
def tower : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ where
  obj k := complex M k.unop
  map f := bonding M (leOfHom f.unop)
  map_id k := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    exact DFunLike.ext _ _ fun _ => rfl
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    exact DFunLike.ext _ _ fun _ => rfl

/-- Every actual bonding map is an epimorphism of complexes, earned degreewise. -/
instance tower_map_epi {k l : ℕᵒᵖ} (f : k ⟶ l) : Epi ((tower M).map f) :=
  HomologicalComplex.epi_of_epi_f _ (fun n => by
    change Epi (cut G p n (leOfHom f.unop))
    infer_instance)

/-- The original full negative model has its actual projection cone to all finite columns. -/
def projectionCone : Cone (tower M) where
  pt := M.complex
  π :=
    { app k := projection M k.unop
      naturality k l f := by
        change 𝟙 M.complex ≫ projection M l.unop =
          projection M k.unop ≫ bonding M (leOfHom f.unop)
        rw [Category.id_comp]
        exact (projection_bonding M (leOfHom f.unop)).symm }

/-- The projection cone retains the original width-k quotient map. -/
@[simp]
theorem projectionCone_π (k : ℕᵒᵖ) : (projectionCone M).π.app k = projection M k.unop := rfl

variable {H : GradedMixed R} (N : NegativeCyclicModel H p)
    (f : MixedMap G H) (g : M.complex ⟶ N.complex)
    (hg : IsNegativeCyclicMap f p M N g)

/-- Original coefficient maps induce an actual natural transformation of finite-column towers. -/
def map : tower M ⟶ tower N where
  app k := ColumnMaps.map f M N g hg k.unop
  naturality k l a := (ColumnMaps.map_bonding f M N g hg (leOfHom a.unop)).symm

/-- The original full-model map commutes with each actual finite projection of the tower map. -/
@[reassoc]
theorem projection_map (k : ℕᵒᵖ) :
    (projectionCone M).π.app k ≫ (map M N f g hg).app k =
      g ≫ (projectionCone N).π.app k :=
  ColumnMaps.projection_map f M N g hg k.unop

/-- The actual coefficient map gives a map of the full-model projection cones. -/
def projectionConeMap :
    (Cone.postcompose (map M N f g hg)).obj (projectionCone M) ⟶ projectionCone N := by
  exact
    { hom := g
      w k := (projection_map M N f g hg k).symm }

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnTower
