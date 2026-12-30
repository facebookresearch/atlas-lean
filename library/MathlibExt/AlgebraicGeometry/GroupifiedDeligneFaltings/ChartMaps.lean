/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.ChartBraiding
public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.ChartUnits

/-!
# Chosen comparison maps on a chart

For a Deligne–Faltings chart over a commutative monoid, the maps for multiplication, positive
weights and transport of the chosen lines are normalized comparisons. The unit comparison factors
through the original unit-labelled line.
-/
@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Algebra
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open ParabolicSheafCategories
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {P : CommMonCat.{u}} (D : DeligneFaltingsChart X P)

/-- The internal-Hom realization of the chosen fraction at a given weight. -/
abbrev std (w : Groupification P) := Realization.standard (D := D) (Rep.chosen w)
/-- Multiplication of the chosen fraction lines is the normalized comparison for their product. -/
lemma trackMul (v w : Groupification P) : Tracks ((std D v).prod D (std D w)) (std D (v * w))
    (chosenMul D v w).hom :=
  Tracks.compare _ _
/-- The chosen positive isomorphism is the comparison to the original positive realization. -/
lemma trackPos (a : P) : Tracks (std D (GrothendieckGroup.of a)) (posReal D a) (positiveIso D
    a).hom := Tracks.compare _ _
/-- Transport along equality of weights is a normalized comparison. -/
lemma trackCast {v w : Groupification P} (h : v = w) : Tracks (std D v) (std D w) (eqToHom
    (congrArg (chosenLine D) h)) := by
  cases h; exact Tracks.id _
/-- Compare the line of the neutral weight with the positive line of the monoid unit. -/
def toPosOne := eqToIso (congrArg (chosenLine D) (map_one GrothendieckGroup.of).symm) ≪≫
    positiveIso D 1
/-- The chosen unit factors through the positive realization of the monoid unit. -/
lemma chosenUnit_hom : (chosenUnit D).hom = (toPosOne D).hom ≫ D.unit.hom := by
  simp only [chosenUnit, toPosOne, Iso.trans_hom, Category.assoc]

/-- The first factor of the chosen unit compares the neutral fraction and the positive unit. -/
lemma trackOne : Tracks (std D 1) (posReal D 1) (toPosOne D).hom :=
  (trackCast D (map_one GrothendieckGroup.of).symm).trans (trackPos D 1)

/-- A pair of composable maps can be tensored with a fixed right identity. -/
lemma tensorMap_comp_left {L M N B : X.Modules} (f : L ⟶ M) (g : M ⟶ N) :
    tensorMap (f ≫ g) (𝟙 B) = tensorMap f (𝟙 B) ≫ tensorMap g (𝟙 B) := by
  rw [← tensorMap_comp, Category.id_comp]
/-- A pair of composable maps can be tensored with a fixed left identity. -/
lemma tensorMap_comp_right {L M N B : X.Modules} (f : L ⟶ M) (g : M ⟶ N) :
    tensorMap (𝟙 B) (f ≫ g) = tensorMap (𝟙 B) f ≫ tensorMap (𝟙 B) g := by
  rw [← tensorMap_comp, Category.id_comp]

end FractionDescent
end
