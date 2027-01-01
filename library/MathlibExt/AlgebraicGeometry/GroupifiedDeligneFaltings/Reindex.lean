/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Chart
public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Cartesian

/-!
# Reindexing on chosen lines and positive weights

For a Deligne–Faltings structure on the small étale site, the chosen reindexing on groupified
lines extends the given reindexing at each positive weight, including the monoid unit.
-/
@[expose] public noncomputable section
open CategoryTheory Opposite Algebra AlgebraicGeometry
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open DeligneFaltingsSheaves ParabolicSheafCategories
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} (E : Structure A)

/-- The chosen reindexing compares the pulled-back realization with the chosen local fraction. -/
lemma trackReindex {U V : X.Etale} (f : V ⟶ U) (p : Groupification (A.obj.obj (op U))) :
    Tracks ((std (E.chart U) p).pullback E f) (std (E.chart V) (groupMap (A.obj.map f.op).hom p))
      (chosenReindex E f p).hom := Tracks.compare _ _

/-- Reindexing of fraction lines agrees with the supplied chart reindexing on positive weights. -/
lemma homPositive {U V : X.Etale} (f : V ⟶ U) (a : A.obj.obj (op U)) :
    (Scheme.Modules.pullback f.left).map (positiveIso (E.chart U) a).hom ≫ (E.reindex f a).hom =
      (chosenReindex E f (GrothendieckGroup.of a)).hom ≫
      eqToHom (congrArg (chosenLine (E.chart V)) (groupMap_of (A.obj.map f.op).hom a)) ≫
      (positiveIso (E.chart V) (A.obj.map f.op a)).hom := by
  have lhs := (Tracks.pull E f (trackPos (E.chart U) a)).trans (Tracks.pull_pos E f a)
  have rhs := (trackReindex E f (GrothendieckGroup.of a)).trans
    ((trackCast (E.chart V) (groupMap_of (A.obj.map f.op).hom a)).trans (trackPos (E.chart V)
      (A.obj.map f.op a)))
  have eq := lhs.unique rhs
  exact eq

/-- The comparison to the unit-labelled line is compatible with reindexing. -/
lemma toPosOne_map {U V : X.Etale} (f : V ⟶ U) :
    (chosenReindex E f 1).hom ≫ eqToHom (congrArg (chosenLine (E.chart V)) (map_one (groupMap
      (A.obj.map f.op).hom))) ≫ (toPosOne (E.chart V)).hom =
    (Scheme.Modules.pullback f.left).map (toPosOne (E.chart U)).hom ≫ (E.reindex f 1).hom ≫
    eqToHom (congrArg (E.chart V).module (map_one (A.obj.map f.op).hom)) := by
  let ρ := (A.obj.map f.op).hom
  have lhs := (trackReindex E f 1).trans ((trackCast (E.chart V) (map_one (groupMap ρ))).trans
    (trackOne (E.chart V)))
  have transportPos {p q : A.obj.obj (op V)} (h : p = q) : Tracks (posReal (E.chart V) p) (posReal
    (E.chart V) q)
      (eqToHom (congrArg (E.chart V).module h)) := by cases h; exact Tracks.id _
  have rhs := (Tracks.pull E f (trackOne (E.chart U))).trans ((Tracks.pull_pos E f 1).trans
    (transportPos ρ.map_one))
  have eq := lhs.unique rhs
  exact eq

end FractionDescent
end
