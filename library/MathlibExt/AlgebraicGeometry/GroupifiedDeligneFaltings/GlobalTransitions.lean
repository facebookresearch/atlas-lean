/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Reindex

/-!
# Identity and composite étale comparison laws

For a Deligne–Faltings structure on the small étale site, reindexing a chosen groupification line
over an identity or composite agrees with the corresponding identity or composite of module
pullbacks.
-/
@[expose] public noncomputable section
open CategoryTheory Opposite Algebra AlgebraicGeometry
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open DeligneFaltingsSheaves ParabolicSheafCategories
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} (E : Structure A)

/-- The fraction comparison along an identity is the module pullback identity. -/
lemma cartesianIdentityLaw : ∀ (U : X.Etale) (p : Groupification (A.obj.obj (op U))),
    (chosenReindex E (𝟙 U) p).hom ≫ eqToHom (congrArg ((chart (E.chart U)).line) (groupIdentity A
      U p)) =
      (Scheme.Modules.pullbackId U.left).hom.app ((chart (E.chart U)).line p) := by
  intro U p
  have lhs := (trackReindex E (𝟙 U) p).trans (trackCast (E.chart U) (groupIdentity A U p))
  have rhs := Tracks.pull_id E (std (E.chart U) p)
  have eq := lhs.unique rhs
  exact eq

/-- The fraction comparisons satisfy the cartesian composition diagram. -/
lemma cartesianCompositionLaw : ∀ {U V W : X.Etale} (f : V ⟶ U) (g : W ⟶ V)
    (p : Groupification (A.obj.obj (op U))),
    (chosenReindex E (g ≫ f) p).hom =
      (Scheme.Modules.pullbackComp g.left f.left).inv.app ((chart (E.chart U)).line p) ≫
      (Scheme.Modules.pullback g.left).map (chosenReindex E f p).hom ≫
      (chosenReindex E g (groupMap (A.obj.map f.op).hom p)).hom ≫
      eqToHom (congrArg ((chart (E.chart W)).line) (groupComposition A f g p).symm) := by
  intro U V W f g p
  have a := Tracks.pull_comp E f g (std (E.chart U) p)
  have b := Tracks.pull E g (trackReindex E f p)
  have c := trackReindex E g (groupMap (A.obj.map f.op).hom p)
  have d := trackCast (E.chart W) (groupComposition A f g p).symm
  have rhs := a.trans (b.trans (c.trans d))
  have eq := (trackReindex E (g ≫ f) p).unique rhs
  exact eq

end FractionDescent
end
