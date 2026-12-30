/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Basic.UnivLE
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Abelian coefficients on the small étale site

For a scheme in universe `u` and a coefficient universe `w` with `UnivLE.{u, w}`,
sheaves with values in `AddCommGrpCat.{w}` admit sheafification and
form a Grothendieck abelian category. Their Ext groups are represented in
the same coefficient universe. Global sections form an additive functor
whenever weak sheafification exists at the coefficient universe, which
includes this setting. The coefficient universe is inferred independently of
the scheme universe; the affine étale subsite computes these structures at
that size.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u w

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [UnivLE.{u, w}]

private instance commonAffineSmall :
    EssentiallySmall.{w} X.AffineEtale := by
  let e₀ := equivSmallModel.{u} X.AffineEtale
  let e₁ := equivSmallModel.{w} (SmallModel.{u} X.AffineEtale)
  exact EssentiallySmall.mk' (e₀.trans e₁)

private instance commonAffineSheafify :
    HasSheafify (Scheme.AffineEtale.topology X) AddCommGrpCat.{w} :=
  hasSheafifyEssentiallySmallSite.{u, w, u + 1, w + 1, w} _ _

private instance commonRestrictionEquivalence :
    ((Scheme.AffineEtale.Spec X).sheafPushforwardContinuous
      AddCommGrpCat.{w} (Scheme.AffineEtale.topology X)
      X.smallEtaleTopology).IsEquivalence :=
  Functor.isEquivalence_of_isOneHypercoverDense.{u}
    (Scheme.AffineEtale.Spec X) (Scheme.AffineEtale.topology X)
    X.smallEtaleTopology AddCommGrpCat.{w}

/-- Abelian-group presheaves on the small étale site admit sheafification
at an independently specified coefficient universe containing the scheme universe. -/
instance hasSheafify_smallEtaleTopology_addCommGrpCat :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{w} :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence
    (Scheme.AffineEtale.topology X) X.smallEtaleTopology (Scheme.AffineEtale.Spec X)

private instance commonAffineGrothendieck :
    IsGrothendieckAbelian.{w}
      (Sheaf (Scheme.AffineEtale.topology X) AddCommGrpCat.{w}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall
    (Scheme.AffineEtale.topology X) AddCommGrpCat.{w}

/-- Abelian sheaves on the small étale site form a Grothendieck abelian
category at an independently specified coefficient universe containing the scheme universe. -/
instance isGrothendieckAbelian_sheaf_smallEtaleTopology_addCommGrpCat :
    IsGrothendieckAbelian.{w}
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) :=
  IsGrothendieckAbelian.of_equivalence
    (((Scheme.AffineEtale.Spec X).sheafPushforwardContinuous
      AddCommGrpCat.{w} (Scheme.AffineEtale.topology X)
      X.smallEtaleTopology).asEquivalence.symm)

omit [UnivLE.{u, w}] in
/-- Global sections of abelian sheaves on the small étale site preserve
sums and zero morphisms. This needs only weak sheafification of abelian
presheaves at the coefficient universe, which is what provides the global
sections functor: global sections are isomorphic to sections over the
terminal object, which are additive. The setting `UnivLE.{u, w}` of this file
is a special case: there `hasSheafify_smallEtaleTopology_addCommGrpCat`
supplies weak sheafification. -/
instance additive_Γ_smallEtaleTopology_addCommGrpCat
    [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{w}] :
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{w}).Additive :=
  have : ((sheafSections X.smallEtaleTopology AddCommGrpCat.{w}).obj
      (Opposite.op (⊤_ X.Etale))).Additive :=
    ⟨fun {_ _ _ _} => rfl⟩
  Functor.additive_of_iso
    (Sheaf.ΓNatIsoSheafSections X.smallEtaleTopology AddCommGrpCat.{w} terminalIsTerminal).symm

end AlgebraicGeometry.Scheme
