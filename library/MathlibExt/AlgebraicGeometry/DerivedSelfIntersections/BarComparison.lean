/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections
public import MathlibExt.AlgebraicGeometry.Modules.BarResolution
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import MathlibExt.CategoryTheory.Functor.Derived.CounitOfResolution

/-!
# Computing derived pullback by a relative bar resolution

For an arbitrary map into a scheme over a field, assuming derived
pullbacks exist, compare the chosen derived pullback with termwise
pullback on the bar resolution. Under the analogous existence hypothesis
for direct images, pushforward along a closed immersion needs no
resolution. Together these identify a model for the derived self-intersection.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

open CategoryTheory BarTotal _root_.AlgebraicGeometry Scheme.Modules FourierMukai

attribute [local instance] HasDerivedCategory.standard

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
  (i : X ⟶ Y)

/-- For every morphism into a scheme over a field, resolving before
termwise pullback and localization inverts all quasi-isomorphisms,
by `Scheme.Modules.quasiIso_pullback_bar`. -/
theorem inverts_bar :
    (quasiIso Y).IsInvertedBy
      (resolution (G := freeLayer p) (structureAdjunction p).counit ⋙ pullbackSource i) := by
  intro P Q a ha
  have : QuasiIso a := ha
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_pullback_bar p i a)

/-- For a morphism into a scheme over a field, if derived pullbacks exist, the derived pullback
counit is invertible at every bar resolution. This follows from
`Functor.isIso_leftDerivedCounit_of_resolution` and the second bar augmentation. -/
theorem isIso_bar_counit [HasDerivedPullbacks.{u}] (P : Cochains Y) :
    IsIso ((derivedPullbackCounit i).app (barComplex p P)) := by
  let L : Cochains Y ⥤ D Y := DerivedCategory.Q
  let σ := counit (G := freeLayer p) (structureAdjunction p).counit
  have hL := Localization.inverts L (quasiIso Y)
  have hσ (Q : Cochains Y) : IsIso (L.map (σ.app Q)) := hL _ (quasiIso_bar p Q)
  have : ∀ Q, IsIso ((Functor.whiskerRight σ L).app Q) := hσ
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight σ L)
  have : IsIso ((pullbackSource i).map (σ.app (barComplex p P))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_pullback_second p i P)
  exact Functor.isIso_leftDerivedCounit_of_resolution (W := quasiIso Y) (derivedPullbackCounit i)
    L.leftUnitor (pullbackSource i).leftUnitor (derivedPullbackCounit i) (by intro Q; simp)
    σ ((MorphismProperty.IsInvertedBy.iff_of_iso (quasiIso Y)
      (asIso (Functor.whiskerRight σ L) ≪≫ L.leftUnitor)).mpr hL) (inverts_bar p i) (barComplex p P)

/-- For any scheme over a field and morphism into it, assuming derived
pullbacks exist, the derived pullback of any complex is represented by
pullback of the bar resolution. -/
def derivedPullbackIsoBar [HasDerivedPullbacks.{u}] (P : Cochains Y) :
    (derivedPullback i).obj (DerivedCategory.Q.obj P) ≅
      (pullbackSource i).obj (barComplex p P) := by
  have := quasiIso_bar p P
  have := isIso_bar_counit p i P
  exact (derivedPullback i).mapIso
    (asIso (DerivedCategory.Q.map
      (augmentation P (G := freeLayer p) (structureAdjunction p).counit))).symm ≪≫
    asIso ((derivedPullbackCounit i).app (barComplex p P))

variable [IsClosedImmersion i]

/-- If derived pushforwards exist, then for a closed immersion the chosen
derived direct image comparison is invertible. Apply
`Functor.isIso_of_isRightDerivedFunctor_of_inverts` to exact pushforward. -/
theorem isIso_pushforwardUnit [HasDerivedPushforwards.{u}] :
    IsIso (derivedPushforwardUnit i) := by
  apply CategoryTheory.Functor.isIso_of_isRightDerivedFunctor_of_inverts
    (derivedPushforward i) (derivedPushforwardUnit i) (W := quasiIso X)
  intro P Q a ha
  have : QuasiIso a := ha
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso Y.Modules
    (((pushforward i).mapHomologicalComplex _).map a)).mpr inferInstance

/-- The actual termwise direct image of the unit in degree zero. -/
abbrev directUnit : Cochains Y :=
  ((pushforward i).mapHomologicalComplex _).obj
    ((CochainComplex.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf))

/-- For a closed immersion into a scheme over a field with derived pullbacks
and pushforwards available, any complex mapping quasi-isomorphically to the
direct image of the unit can be used in the bar model for self-intersection. -/
def selfIntersectionIsoBar [HasDerivedPullbacks.{u}] [HasDerivedPushforwards.{u}]
    (P : Cochains Y) (a : P ⟶ directUnit i) [QuasiIso a] :
    selfIntersection i ≅ (pullbackSource i).obj (barComplex p P) := by
  have := isIso_pushforwardUnit i
  let M := SheafOfModules.unit X.ringCatSheaf
  let U := (CochainComplex.singleFunctor X.Modules 0).obj M
  exact (derivedPullback i).mapIso
    ((derivedPushforward i).mapIso ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app M) ≪≫
      (asIso ((derivedPushforwardUnit i).app U)).symm ≪≫
      (asIso (DerivedCategory.Q.map a)).symm) ≪≫ derivedPullbackIsoBar p i P

/-- An object of the derived category of module sheaves represented by a
complex with zero differentials is formal. Use `ShortComplex.cyclesIsoX₂`,
`ShortComplex.asIsoHomologyπ`, and `DerivedCategory.homologyFunctorFactors`
to identify the terms with the actual derived cohomology objects. -/
theorem isFormal_of_zero_differential (M : D X) (P : Cochains X)
    (e : M ≅ DerivedCategory.Q.obj P) (hd : ∀ i j, P.d i j = 0) : IsFormal M := by
  have a (n : ℤ) : (formalCohomologyComplex M).X n ≅ P.X n :=
    (DerivedCategory.homologyFunctor X.Modules n).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors X.Modules n).app P ≪≫
      ((P.sc n).asIsoHomologyπ (hd _ _)).symm ≪≫ (P.sc n).cyclesIsoX₂ (hd _ _)
  refine ⟨e ≪≫ DerivedCategory.Q.mapIso
    (HomologicalComplex.Hom.isoOfComponents a ?_).symm⟩
  intro n m _
  change _ ≫ P.d n m = 0 ≫ _
  rw [hd, Limits.comp_zero, Limits.zero_comp]

end MathlibExt.AlgebraicGeometry.DerivedSelfIntersections
