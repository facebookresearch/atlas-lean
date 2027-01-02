/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnDiagrams

/-!
# Actual finite negative-column maps after good truncation and Dold--Kan

The existing cochain-to-simplicial-set functor realizes the actual finite
column complexes after the prescribed shift. Full negative products give
the realized projection cone. Its ordinary simplicial-set limit comparison
is a constructed map, with the actual finite-level components.

The strict cochain limit isomorphism can be realized as an isomorphism to
the realization of the cochain limit. Preservation of the infinite tower
limit by realization is not asserted, and no periodic or Milnor outcome is
an input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns
open MathlibExt.DGSource

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnRealization

variable {R : Type u} [CommRing R] {G : GradedMixed R} {p : ℤ}
    (M : NegativeCyclicModel G p) (s : ℤ)

/-- The existing good-truncation/Dold--Kan realization with the actual cochain shift. -/
def realization : CochainComplex (ModuleCat.{u} R) ℤ ⥤ SSet.{u} :=
  shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) s ⋙ cochainToSSet R

/-- The shifted finite-column complexes and bonding maps form the realized inverse tower. -/
def tower : ℕᵒᵖ ⥤ SSet.{u} := ColumnTower.tower M ⋙ realization (R := R) s

/-- The full negative product model has its actual realized finite-column projection cone. -/
def projectionCone : Cone (tower M s) where
  pt := (realization (R := R) s).obj M.complex
  π :=
    { app k := (realization (R := R) s).map (projection M k.unop)
      naturality k l f := by
        change 𝟙 _ ≫ (realization (R := R) s).map (projection M l.unop) =
          (realization (R := R) s).map (projection M k.unop) ≫
            (realization (R := R) s).map (bonding M (leOfHom f.unop))
        rw [Category.id_comp, ← Functor.map_comp, projection_bonding] }

/-- The ordinary realized-tower comparison is an actual map constructed from the projection cone. -/
def limitComparison : (realization (R := R) s).obj M.complex ⟶ limit (tower M s) :=
  limit.lift (tower M s) (projectionCone M s)

/-- The realized limit comparison retains each original finite-column simplicial projection. -/
@[reassoc (attr := simp)]
theorem limitComparison_π (k : ℕᵒᵖ) :
    limitComparison M s ≫ limit.π (tower M s) k =
      (realization (R := R) s).map (projection M k.unop) :=
  limit.lift_π _ _

/-- Realizing the proved strict cochain isomorphism gives its actual image isomorphism. -/
def realizedProductLimitIso :
    (realization (R := R) s).obj M.complex ≅
      (realization (R := R) s).obj (limit (ColumnTower.tower M)) :=
  (realization (R := R) s).mapIso (ColumnLimit.productLimitIso M)

variable {H : GradedMixed R} (N : NegativeCyclicModel H p)
    (f : MixedMap G H) (g : M.complex ⟶ N.complex)
    (hg : IsNegativeCyclicMap f p M N g)

include f g hg in
/-- Original coefficient maps retain their actual finite-column maps after realization. -/
def map : tower M s ⟶ tower N s :=
  Functor.whiskerRight (ColumnTower.map M N f g hg) (realization (R := R) s)

/-- The actual full-model coefficient map agrees with the realized ordinary limit comparison. -/
@[reassoc]
theorem limitComparison_naturality :
    (realization (R := R) s).map g ≫ limitComparison N s =
      limitComparison M s ≫ limMap (map M s N f g hg) := by
  apply limit.hom_ext
  intro k
  rw [Category.assoc, limitComparison_π, Category.assoc, limMap_π,
    ← Category.assoc, limitComparison_π]
  change (realization (R := R) s).map g ≫ (realization (R := R) s).map (projection N k.unop) =
    (realization (R := R) s).map (projection M k.unop) ≫
      (realization (R := R) s).map (ColumnMaps.map f M N g hg k.unop)
  rw [← Functor.map_comp, ← Functor.map_comp, ColumnMaps.projection_map]

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnRealization
