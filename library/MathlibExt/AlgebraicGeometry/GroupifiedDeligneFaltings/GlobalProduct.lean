/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Reindex

/-!
# Multiplication and étale reindexing of fraction lines

For a Deligne–Faltings structure on the small étale site, reindexing a product of arbitrary
groupified lines equals the product of their reindexings via the structure’s tensor pullback
comparison.
-/
@[expose] public noncomputable section
open CategoryTheory Opposite Algebra AlgebraicGeometry
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open DeligneFaltingsSheaves ParabolicSheafCategories
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} (E : Structure A)

/-- Reindexing a multiplication is the tensor of the two reindexings followed by multiplication. -/
lemma cartesianProductLaw : ∀ {U V : X.Etale} (f : V ⟶ U) (p q : Groupification (A.obj.obj (op U))),
    (Scheme.Modules.pullback f.left).map ((chart (E.chart U)).multiplication p q).hom ≫
      (chosenReindex E f (p * q)).hom =
    ((E.tensorPullback f).comparison ((chart (E.chart U)).line p) ((chart (E.chart U)).line
      q)).hom ≫
      tensorMap (chosenReindex E f p).hom (chosenReindex E f q).hom ≫
      ((chart (E.chart V)).multiplication (groupMap (A.obj.map f.op).hom p)
        (groupMap (A.obj.map f.op).hom q)).hom ≫
      eqToHom (congrArg ((chart (E.chart V)).line) (map_mul (groupMap (A.obj.map f.op).hom) p
        q).symm) := by
  intro U V f p q
  let D := E.chart U
  let B := E.chart V
  let h := (map_mul (groupMap (A.obj.map f.op).hom) p q).symm
  have lhs := (Tracks.pull E f (trackMul D p q)).trans (trackReindex E f (p * q))
  have reindexed := (trackReindex E f p).tensor (trackReindex E f q)
  have out := (trackMul B _ _).trans (trackCast B h)
  have rhs := (Tracks.pull_product E f (std D p) (std D q)).trans (reindexed.trans out)
  have eq := lhs.unique rhs
  with_reducible exact eq

end FractionDescent
end
