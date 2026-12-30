/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.ChartMaps

/-!
# Positive normalization and unit laws on chosen weights

For a Deligne–Faltings chart over a commutative monoid, the chosen multiplication extends
positive chart multiplication and satisfies the left and right tensor unit laws on every
groupification weight.
-/
@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Algebra
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open ParabolicSheafCategories
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {P : CommMonCat.{u}} (D : DeligneFaltingsChart X P)

/-- The identifications of positive lines intertwine the two multiplication maps. -/
lemma positiveMultiplicationLaw : ∀ p q : P,
    tensorMap (positiveIso D p).hom (positiveIso D q).hom ≫ (D.multiplication p q).hom =
      (chosenMul D (Algebra.GrothendieckGroup.of p) (Algebra.GrothendieckGroup.of q)).hom ≫
        eqToHom (congrArg (chosenLine D) (map_mul Algebra.GrothendieckGroup.of p q).symm) ≫
        (positiveIso D (p * q)).hom := by
  intro p q
  have a := ((trackPos D p).tensor (trackPos D q)).trans (Tracks.pos_mul (D := D) p q)
  have c := (trackCast D (map_mul GrothendieckGroup.of p q).symm).trans (trackPos D (p * q))
  have b := (trackMul D (GrothendieckGroup.of p) (GrothendieckGroup.of q)).trans c
  have comparison := a.unique b
  dsimp only [std, chosenLine, Realization.prod, posReal, Realization.standard] at comparison ⊢
  with_reducible exact comparison

/-- Multiplication by the neutral weight on the left is the native tensor left unitor. -/
lemma leftUnitLaw : ∀ p,
    (chosenMul D 1 p).hom ≫ eqToHom (congrArg (chosenLine D) (one_mul p)) =
      tensorMap (chosenUnit D).hom (𝟙 (chosenLine D p)) ≫
        (tensorLeftUnit X (chosenLine D p)).hom := by
  intro p
  have lhs := (trackMul D 1 p).trans (trackCast D (one_mul p))
  have rhs := ((trackOne D).tensor (Tracks.id (std D p))).trans (Tracks.pos_left_unit (std D p))
  rw [chosenUnit_hom, tensorMap_comp_left, Category.assoc]
  have out := lhs.unique rhs
  dsimp only [std, chosenLine, Realization.prod, posReal, Realization.standard] at out ⊢
  with_reducible exact out

/-- Multiplication by the neutral weight on the right is the native tensor right unitor. -/
lemma rightUnitLaw : ∀ p,
    (chosenMul D p 1).hom ≫ eqToHom (congrArg (chosenLine D) (mul_one p)) =
      tensorMap (𝟙 (chosenLine D p)) (chosenUnit D).hom ≫
        (tensorRightUnit X (chosenLine D p)).hom := by
  intro p
  have lhs := (trackMul D p 1).trans (trackCast D (mul_one p))
  have rhs := ((Tracks.id (std D p)).tensor (trackOne D)).trans (Tracks.pos_right_unit (std D p))
  rw [chosenUnit_hom, tensorMap_comp_right, Category.assoc]
  have out := lhs.unique rhs
  dsimp only [std, chosenLine, Realization.prod, posReal, Realization.standard] at out ⊢
  with_reducible exact out

end FractionDescent
end
