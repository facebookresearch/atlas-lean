/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.RingEquivTensor
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Length

/-!
# Tor lengths under a change of rings by an isomorphism

Restriction of scalars carries a projective resolution to a projective resolution and
commutes with tensoring. This compares the homology modules before taking lengths.
-/

open CategoryTheory CategoryTheory.MonoidalCategory

namespace ModuleCat

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

private noncomputable def restrictTorIso (e : R ≃+* S) (X Y : ModuleCat.{u} S) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) n).obj ((restrictScalars e.toRingHom).obj X)).obj
        ((restrictScalars e.toRingHom).obj Y) ≅
      (restrictScalars e.toRingHom).obj (((Tor (ModuleCat.{u} S) n).obj X).obj Y) := by
  let F := restrictScalars.{u} e.toRingHom
  letI : F.IsEquivalence := (restrictScalarsEquivalenceOfRingEquiv e).isEquivalence_functor
  let P := projectiveResolution Y
  let T := (tensoringLeft (ModuleCat.{u} S)).obj X
  let K := (T.mapHomologicalComplex (.down ℕ)).obj P.complex
  let α := restrictScalarsTensoringLeftIsoOfRingEquiv e X
  refine (F.mapProjectiveResolution P).isoLeftDerivedObj _ n ≪≫ ?_ ≪≫
    (F.mapIso (P.isoLeftDerivedObj T n)).symm
  exact (HomologicalComplex.homologyFunctor _ _ n).mapIso
    ((NatIso.mapHomologicalComplex α (.down ℕ)).app P.complex) ≪≫ (K.sc n).mapHomologyIso F

/-- If each of two modules over `R` is identified with the restriction of an `S`-module
along a ring equivalence `R ≃+* S`, their Tor modules have the same length in each degree. -/
public theorem length_tor_of_ringEquiv (e : R ≃+* S) {M N : ModuleCat.{u} R}
    {X Y : ModuleCat.{u} S} (i : M ≅ (restrictScalars e.toRingHom).obj X)
    (j : N ≅ (restrictScalars e.toRingHom).obj Y) (n : ℕ) :
    Module.length R (((Tor (ModuleCat.{u} R) n).obj M).obj N) =
      Module.length S (((Tor (ModuleCat.{u} S) n).obj X).obj Y) := by
  let Z := ((Tor (ModuleCat.{u} S) n).obj X).obj Y
  let a := ((Tor (ModuleCat.{u} R) n).mapIso i).app N ≪≫
    ((Tor (ModuleCat.{u} R) n).obj _).mapIso j ≪≫ restrictTorIso e X Y n
  refine a.toLinearEquiv.length_eq.trans ?_
  let := e.toRingHom.toAlgebra
  let : Module R Z := Module.compHom Z e.toRingHom
  have : IsScalarTower R S Z := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact Module.length_eq_of_surjective (S := R) (R := S) (M := Z) e.surjective

end ModuleCat
