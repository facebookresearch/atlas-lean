/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Reindex

/-!
# Normalization of the étale unit comparison

For a Deligne–Faltings structure on the small étale site, reindexing the chosen neutral line
agrees with pulling back its trivialization and applying the structure-sheaf unit map.
-/
@[expose] public noncomputable section
open CategoryTheory Opposite Algebra AlgebraicGeometry
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open DeligneFaltingsSheaves ParabolicSheafCategories
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} (E : Structure A)

private lemma unitSquare {C V : Type*} [Category* C] [Category* V] (F : C ⥤ V)
    {L D O : C} {M K T N Q : V} (a : L ⟶ D) (b : D ⟶ O) (u : L ⟶ O)
    (r : F.obj L ⟶ T) (k : T ⟶ M) (ap : M ⟶ K) (bp : K ⟶ Q) (up : M ⟶ Q)
    (d : F.obj D ⟶ N) (e : N ⟶ K) (c : F.obj O ⟶ Q)
    (hu : u = a ≫ b) (hv : up = ap ≫ bp)
    (h : r ≫ k ≫ ap = F.map a ≫ d ≫ e) (h' : d ≫ e ≫ bp = F.map b ≫ c) :
    r ≫ k ≫ up = F.map u ≫ c := by
  rw [hu, hv, Functor.map_comp, Category.assoc, ← h']
  simpa only [Category.assoc] using congrArg (· ≫ bp) h

/-- The reindexing of the neutral weight respects the pullback of the structure sheaf. -/
lemma unitComparison {U V : X.Etale} (f : V ⟶ U) :
    (chosenReindex E f 1).hom ≫ eqToHom (congrArg (chosenLine (E.chart V))
      (map_one (groupMap (A.obj.map f.op).hom))) ≫ (chosenUnit (E.chart V)).hom =
    (Scheme.Modules.pullback f.left).map (chosenUnit (E.chart U)).hom ≫
      (pullbackStructureModuleIso f.left).hom :=
  unitSquare (Scheme.Modules.pullback f.left) (toPosOne (E.chart U)).hom (E.chart U).unit.hom _
    (chosenReindex E f 1).hom _ (toPosOne (E.chart V)).hom (E.chart V).unit.hom _
    (E.reindex f 1).hom _ _ (chosenUnit_hom _) (chosenUnit_hom _) (toPosOne_map E f)
      (E.reindex_unit f)

end FractionDescent
end
