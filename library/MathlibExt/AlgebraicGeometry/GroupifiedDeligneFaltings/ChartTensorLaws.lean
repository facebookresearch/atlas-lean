/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.ChartMaps

/-!
# Associativity and symmetry on chosen groupification weights

For a Deligne–Faltings chart over a commutative monoid, multiplication on the chosen
groupification lines satisfies associativity with the native triple-tensor comparisons and
symmetry with the native swap.
-/
@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Algebra
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open ParabolicSheafCategories
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {P : CommMonCat.{u}} (D : DeligneFaltingsChart X P)

/-- The two products of three chosen lines agree on the native triple tensor. -/
lemma associativityLaw : ∀ p q r,
    tripleLeft X (chosenLine D p) (chosenLine D q) (chosenLine D r) ≫
      tensorMap (chosenMul D p q).hom (𝟙 (chosenLine D r)) ≫ (chosenMul D (p * q) r).hom =
    tripleRight X (chosenLine D p) (chosenLine D q) (chosenLine D r) ≫
      tensorMap (𝟙 (chosenLine D p)) (chosenMul D q r).hom ≫ (chosenMul D p (q * r)).hom ≫
      eqToHom (congrArg (chosenLine D) (mul_assoc p q r).symm) := by
  intro p q r
  have lhs := ((trackMul D p q).tensor (Tracks.id (std D r))).trans (trackMul D (p * q) r)
  have rhs := (Tracks.associator (std D p) (std D q) (std D r)).trans
    (((Tracks.id (std D p)).tensor (trackMul D q r)).trans ((trackMul D p (q * r)).trans
      (trackCast D (mul_assoc p q r).symm)))
  have eq := lhs.unique rhs
  dsimp only [std, chosenLine, Realization.prod, posReal, Realization.standard] at eq ⊢
  rw [eq, ← Category.assoc, tripleLeft_comp_tensorAssociator_hom]

/-- Multiplication respects the native swap of the two tensor factors. -/
lemma symmetryLaw : ∀ p q,
    (chosenMul D p q).hom = (tensorSwap X (chosenLine D p) (chosenLine D q)).hom ≫
      (chosenMul D q p).hom ≫ eqToHom (congrArg (chosenLine D) (mul_comm q p)) := by
  intro p q
  exact (trackMul D p q).unique ((Tracks.swap (std D p) (std D q)).trans
      ((trackMul D q p).trans (trackCast D (mul_comm q p))))

end FractionDescent
end
