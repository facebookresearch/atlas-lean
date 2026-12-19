/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialSpec
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth

/-!
# Tests for the universal property and affine computation of the relative Kähler sheaf
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

#check @AlgebraicGeometry.Scheme.Modules.presheafOfModulesOfCommRing
#check @AlgebraicGeometry.Scheme.Hom.kaehlerPresheafHomEquiv
#check @AlgebraicGeometry.Scheme.Hom.kaehlerHomEquiv
#check @AlgebraicGeometry.Scheme.Hom.kaehlerDerivation
#check @AlgebraicGeometry.Scheme.Hom.kaehlerHomEquiv_apply
#check @AlgebraicGeometry.Scheme.Hom.kaehlerHomEquiv_apply_d
#check @AlgebraicGeometry.Scheme.Hom.kaehlerHomEquiv_symm_comp
#check @AlgebraicGeometry.Scheme.Hom.kaehlerHomEquiv_symm_d
#check @AlgebraicGeometry.Scheme.Hom.kaehler_hom_ext
#check @AlgebraicGeometry.Scheme.constToPresheaf_Spec_map_app
#check @AlgebraicGeometry.Scheme.kaehlerSpecIso
#check @AlgebraicGeometry.Scheme.kaehlerSpecΓIso
#check @AlgebraicGeometry.Scheme.kaehlerSpecΓIso_hom_d
#check @AlgebraicGeometry.Scheme.isQuasicoherent_kaehler_Spec_map
#check @AlgebraicGeometry.Scheme.kaehlerSpecIsoFree
#check @AlgebraicGeometry.Scheme.kaehlerSpecIsoUnit
#check @AlgebraicGeometry.Scheme.exists_iso_free_kaehler_of_isStandardSmoothOfRelativeDimension
#check @KaehlerDifferential.linearEquivOfIsLocalizedModuleAway
#check @KaehlerDifferential.linearEquivOfIsLocalizedModuleAway_map
#check @KaehlerDifferential.dOfLocalization
#check @KaehlerDifferential.dOfLocalization_naturality

/-- The affine line over `ℤ`: `Γ(𝔸¹_ℤ, Ω_{𝔸¹/ℤ}) ≅ Ω[ℤ[X]⁄ℤ]`. -/
noncomputable example :
    let f : CommRingCat.of ℤ ⟶ CommRingCat.of (Polynomial ℤ) :=
      CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))
    moduleSpecΓFunctor.obj (Spec.map f).kaehler ≅ CommRingCat.KaehlerDifferential f :=
  kaehlerSpecΓIso _

/-- The sheaf of relative differentials of `Spec ℤ[X]` over `ℤ` is quasi-coherent. -/
example : (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ)))).kaehler.IsQuasicoherent :=
  inferInstance

/-- On `Spec ℤ[X]` over `ℤ`, the global-sections isomorphism sends the universal derivation of
`X` to `d X`. -/
example :
    (kaehlerSpecΓIso (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ)))).hom
      ((Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ)))).kaehlerDerivation.d
        (X := .op ⊤) ((ΓSpecIso (CommRingCat.of (Polynomial ℤ))).inv Polynomial.X)) =
      CommRingCat.KaehlerDifferential.d Polynomial.X :=
  kaehlerSpecΓIso_hom_d _ _

/-- Over any scheme over `Spec R`, morphisms out of `Ω_{X/R}` are derivations. -/
noncomputable example (R : Type) [CommRing R] (X : Scheme) (f : X ⟶ Spec (CommRingCat.of R))
    (F : X.Modules) :
    (f.kaehler ⟶ F) ≃ F.presheafOfModulesOfCommRing.Derivation' f.constToPresheaf :=
  f.kaehlerHomEquiv F

/-- The morphism attached to a derivation `D` sends `d s` to `D s`. -/
example (R : Type) [CommRing R] (X : Scheme) (f : X ⟶ Spec (CommRingCat.of R))
    (F : X.Modules) (D : F.presheafOfModulesOfCommRing.Derivation' f.constToPresheaf)
    (U : X.Opens) (s : Γ(X, U)) :
    ((f.kaehlerHomEquiv F).symm D).val.app (.op U) (f.kaehlerDerivation.d (X := .op U) s) =
      D.d (X := .op U) s :=
  f.kaehlerHomEquiv_symm_d F D s

/-- The affine line `Spec ℤ[X]` over `ℤ`: its sheaf of relative differentials is free on a set
with one element. -/
example : ∃ ι : Type, Cardinal.mk ι = 1 ∧
    Nonempty ((Spec.map (CommRingCat.ofHom (algebraMap ℤ (MvPolynomial (Fin 1) ℤ)))).kaehler ≅
      SheafOfModules.free ι) :=
  exists_iso_free_kaehler_of_isStandardSmoothOfRelativeDimension 1

/-- The same over any nontrivial commutative base `R`, with the caller's algebra structure on
`MvPolynomial (Fin 1) R`. -/
example (R : Type) [CommRing R] [Nontrivial R] : ∃ ι : Type, Cardinal.mk ι = 1 ∧
    Nonempty ((Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 1) R)))).kaehler ≅
      SheafOfModules.free ι) :=
  exists_iso_free_kaehler_of_isStandardSmoothOfRelativeDimension 1

/-- The localization equivalence on the standard models: `Ω[A_g⁄R]` is the localization of
`Ω[A⁄R]` away from `g`, as a module over `A_g`. -/
noncomputable example (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (g : A) :
    Ω[Localization.Away g⁄R] ≃ₗ[Localization.Away g] LocalizedModule (.powers g) Ω[A⁄R] :=
  KaehlerDifferential.linearEquivOfIsLocalizedModuleAway g
    (LocalizedModule.mkLinearMap (.powers g) Ω[A⁄R])

/-- The equivalence sends the image of `x ∈ Ω[A⁄R]` to the fraction `x / 1`. -/
example (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (g : A) (x : Ω[A⁄R]) :
    KaehlerDifferential.linearEquivOfIsLocalizedModuleAway g
        (LocalizedModule.mkLinearMap (.powers g) Ω[A⁄R])
        (KaehlerDifferential.map R R A (Localization.Away g) x) =
      LocalizedModule.mk x 1 := by
  rw [KaehlerDifferential.linearEquivOfIsLocalizedModuleAway_map]
  rfl

/-- On the standard models `S = A_g`, `N = (Ω[A⁄R])_g` and the canonical map
`t : Ω[A⁄R] → N`, the localization equivalence sends `d (a / 1)` to `t (d a) = (d a) / 1`. -/
example (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (g a : A) :
    KaehlerDifferential.linearEquivOfIsLocalizedModuleAway g
        (LocalizedModule.mkLinearMap (.powers g) Ω[A⁄R])
        (KaehlerDifferential.D R (Localization.Away g) (algebraMap A (Localization.Away g) a)) =
      LocalizedModule.mk (KaehlerDifferential.D R A a) 1 :=
  KaehlerDifferential.linearEquivOfIsLocalizedModuleAway_D_algebraMap g _ a

/-- On the same models, `dOfLocalization` sends `a / 1` to `(d a) / 1`. -/
example (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (g a : A) :
    KaehlerDifferential.dOfLocalization (R := R) g
        (LocalizedModule.mkLinearMap (.powers g) Ω[A⁄R])
        (algebraMap A (Localization.Away g) a) =
      LocalizedModule.mk (KaehlerDifferential.D R A a) 1 :=
  KaehlerDifferential.dOfLocalization_algebraMap g _ a

/-- The universal derivation is the sheafification unit applied to Kähler differentials. -/
example {R : Type} [CommRing R] {X : AlgebraicGeometry.Scheme.{0}}
    (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of R)) (U : X.Opens) (s : Γ(X, U)) :
    (AlgebraicGeometry.Scheme.Hom.kaehlerDerivation f).d (X := Opposite.op U) s =
      f.kaehlerToSections U (CommRingCat.KaehlerDifferential.d s) :=
  AlgebraicGeometry.Scheme.Hom.kaehlerDerivation_d f U s
