/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.PullbackQuasiIso
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import MathlibExt.Algebra.Category.ModuleCat.Sheaf.ProjectiveSource
import MathlibExt.Algebra.Homology.DerivedCategory.CounitOfProjectiveSource

/-!
# The derived inverse image of small étale modules with projective stalks

A small étale module has projective stalks if its stalks at all geometric points are projective.
This property is preserved by inverse images, and the derived inverse image of a bounded above
complex of small étale modules with projective stalks is computed termwise.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels

universe u

set_option backward.isDefEq.respectTransparency false

public section

namespace MathlibExt.AlgebraicGeometry.SmallEtaleDerivedPullback

attribute [local instance] HasDerivedCategory.standard

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X}

private theorem sections_ext (Y : Scheme.{u}) (M : EtaleModules O Y) (V : Y.Etale)
    (m m' : M.val.obj (op V))
    (h : ∀ (i : SmallModel.{u} Y.AffineEtale)
      (f : (Scheme.AffineEtale.Spec Y).obj ((equivSmallModel.{u} Y.AffineEtale).inverse.obj i) ⟶ V),
        (M.val.map f.op).hom m = (M.val.map f.op).hom m') : m = m' := by
  let G := Scheme.AffineEtale.Spec Y
  let e := equivSmallModel.{u} Y.AffineEtale
  apply Functor.IsCoverDense.ext (K := Y.smallEtaleTopology) G
    ((sheafCompose Y.smallEtaleTopology (forget AddCommGrpCat.{u})).obj
      ((SheafOfModules.toSheaf _).obj M)) V
  intro Z a
  let b : G.obj (e.inverse.obj (e.functor.obj Z)) ≅ G.obj Z := G.mapIso (e.unitIso.app Z).symm
  have h₁ := h (e.functor.obj Z) (b.hom ≫ a)
  have h₂ : a = b.inv ≫ b.hom ≫ a := by simp
  have h₃ (x : M.val.obj (op V)) : (M.val.map a.op).hom x =
      (M.val.map b.inv.op).hom ((M.val.map (b.hom ≫ a).op).hom x) := by
    rw [← PresheafOfModules.map_comp_apply, ← op_comp, ← h₂]
  exact (h₃ m).trans ((congrArg (M.val.map b.inv.op).hom h₁).trans (h₃ m').symm)

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The fibre functor of the image of a geometric point is the fibre functor of the point applied
to the base change. -/
private noncomputable def pointFiberIso (s : Spec (.of Ω) ⟶ X) :
    (Scheme.pointSmallEtale (s ≫ f)).fiber ≅
      etaleBaseChange f ⋙ (Scheme.pointSmallEtale s).fiber :=
  NatIso.ofComponents (fun U =>
    ((Over.mapPullbackAdj f).homEquiv (Over.mk s) ((Scheme.Etale.forget Y).obj U)).toIso) (by
    intro U V g
    apply ConcreteCategory.hom_ext
    intro a
    have h := (Over.mapPullbackAdj f).homEquiv_naturality_right (X := Over.mk s) a
      ((Scheme.Etale.forget Y).map g)
    exact h)

-- A small étale module has projective stalks if its stalk at every geometric point, that is, at
-- every morphism from the spectrum of a separably closed field, is a projective module over the
-- stalk of the structure sheaf.
@[expose] def HasProjectiveStalks (M : EtaleModules O Y) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y),
    Projective ((SheafOfModules.stalkFunctor (Scheme.pointSmallEtale s)
      (R := etaleStructureRing O Y)).obj M)

-- The inverse image along a morphism of schemes of a small étale module with projective stalks has
-- projective stalks.
theorem HasProjectiveStalks.modulePullback {f : X ⟶ Y} (D : EtaleRingedMapSource O f)
    {M : EtaleModules O Y} (hM : HasProjectiveStalks M) :
    HasProjectiveStalks ((etaleModulePullback D).obj M) := by
  let := D.continuous
  let := D.rightAdjoint
  intro Ω _ _ s
  let r := (SheafOfModules.pointRingMap D.ringMap (pointFiberIso f s)).hom
  have := (ModuleCat.induceRestrictScalarsAdj.{u, u, u} r).map_projective _ (hM Ω (s ≫ f))
  exact this.of_iso ((SheafOfModules.pullbackCompStalkIso D.ringMap (pointFiberIso f s)).symm.app M)

/-- The inverse image preserves quasi-isomorphisms between bounded above complexes of small étale
modules with projective stalks. -/
private theorem quasiIso_modulePullback_map {f : X ⟶ Y} (D : EtaleRingedMapSource O f)
    {M N : CochainComplex (EtaleModules O Y) ℤ} (g : M ⟶ N) (n : ℤ)
    [M.IsStrictlyLE n] [N.IsStrictlyLE n] (hM : ∀ j, HasProjectiveStalks (M.X j))
    (hN : ∀ j, HasProjectiveStalks (N.X j)) [QuasiIso g] :
    QuasiIso (((etaleModulePullback D).mapHomologicalComplex (.up ℤ)).map g) := by
  let := D.continuous
  let := D.rightAdjoint
  let := D.additive
  let s (x : X) := (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField x)) X).2
    ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩
  exact SheafOfModules.quasiIso_pullback_map_of_projective_stalks D.ringMap
    (fun x => Scheme.pointSmallEtale (s x ≫ f)) (fun x => Scheme.pointSmallEtale (s x))
    (fun x => pointFiberIso f (s x)) (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X) g n
    (fun x j => hM j _ (s x ≫ f)) (fun x j => hN j _ (s x ≫ f))

-- The derived inverse image along a morphism of schemes of a bounded above complex of small étale
-- modules with projective stalks is the termwise inverse image: on such a complex, the canonical
-- map from the derived inverse image to the termwise inverse image is an isomorphism.
theorem isIso_derivedPullbackCounit_app {f : X ⟶ Y} {D : EtaleRingedMapSource O f}
    (L : EtaleDerivedPullbackSource D) (R : CochainComplex (EtaleModules O Y) ℤ) (n : ℤ)
    [R.IsStrictlyLE n] (hR : ∀ j, HasProjectiveStalks (R.X j)) :
    IsIso ((etaleDerivedPullbackCounit L).app R) := by
  have : LocallySmall.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :=
    (Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology Y AddCommGrpCat.{u}).locallySmall
  obtain ⟨A, _, _, _, a, r, _, _, _, _, c, ha⟩ :=
    SheafOfModules.exists_projective_source (R := etaleStructureRing O Y) (sections_ext (O := O) Y)
  exact isIso_leftDerivedCounit_of_projective_source a r c (etaleModulePullback D)
    (etaleDerivedPullbackCounit L) HasProjectiveStalks (fun P hP _ _ _ s => ha P hP _)
    (fun _ _ g n _ _ hK hL _ => quasiIso_modulePullback_map D g n hK hL) R n hR

end MathlibExt.AlgebraicGeometry.SmallEtaleDerivedPullback
