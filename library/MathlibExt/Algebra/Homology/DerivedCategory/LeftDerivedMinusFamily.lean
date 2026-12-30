/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.LeftDerivedMinusNaturality

/-!
# Parameter families of bounded-above left derived functors

Let `C,D` be abelian with independently chosen derived categories for the two categories, and
suppose `C` has enough projectives. An arbitrary category `I` may
index additive functors `Fᵢ : C ⥤ D`. The derived natural transformations give a functorial
family on `DerivedCategory.Minus C` and its associated bifunctor.

The counits form a natural transformation of functors from `CochainComplex.Minus C`
to `I ⥤ DerivedCategory.Minus D`, simultaneously recording parameter and source
naturality. On a bounded-above complex of projectives, its components form a natural
computation isomorphism. All category, parameter, and derived-category universes are independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe uC vC uD vD uI vI wC wD

namespace DerivedCategory.LeftDerivedMinusFamily

section Underived

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {I : Type uI} [Category.{vI} I]
  (F : I ⥤ (C ⥤ D)) [∀ i : I, (F.obj i).Additive]

/-- For preadditive `C`, abelian `D`, a chosen derived category of `D`, and a family of additive
`Fᵢ`, the family of termwise mapped bounded-above complexes (`CochainComplex.Minus C`) followed by
localization. Abelian `C` is a special case. -/
def underived : I ⥤ (CochainComplex.Minus C ⥤ DerivedCategory.Minus D) where
  obj i := LeftDerivedMinus.underived (F.obj i)
  map f := LeftDerivedMinus.underivedMap (F.map f)
  map_id i := by
    rw [F.map_id]
    simp only [LeftDerivedMinus.underivedMap, LeftDerivedMinus.underived,
      NatTrans.mapCochainComplexMinus_id,
      Functor.whiskerRight_id']
  map_comp f g := by
    rw [F.map_comp]
    simp only [LeftDerivedMinus.underivedMap, LeftDerivedMinus.underived,
      NatTrans.mapCochainComplexMinus_comp,
      Functor.whiskerRight_comp]

/-- For preadditive `C`, abelian `D`, a chosen derived category of `D`, and a family of additive
`Fᵢ`, evaluation of its termwise-localization family at a bounded-above complex. Abelian `C` is a
special case. -/
def atComplex (K : CochainComplex.Minus C) : I ⥤ DerivedCategory.Minus D :=
  (underived F).flip.obj K

section FamilyMaps

variable {F} {G : I ⥤ (C ⥤ D)} [∀ i : I, (G.obj i).Additive]

/-- For preadditive `C`, abelian `D`, a chosen derived category of `D`, and families with additive
objects, a family transformation induces the termwise-localization transformation. Abelian `C` is
a special case. -/
def underivedMap (τ : F ⟶ G) : underived F ⟶ underived G where
  app i := LeftDerivedMinus.underivedMap (τ.app i)
  naturality {i j} f := by
    dsimp only [underived, LeftDerivedMinus.underivedMap, LeftDerivedMinus.underived]
    rw [← Functor.whiskerRight_comp, ← NatTrans.mapCochainComplexMinus_comp,
      τ.naturality f, NatTrans.mapCochainComplexMinus_comp, Functor.whiskerRight_comp]

/-- For preadditive `C`, abelian `D`, a chosen derived category of `D`, and additive parameter
families, evaluation of an induced termwise-localization transformation. Abelian `C` is a special
case. -/
def mapAtComplex (τ : F ⟶ G) (K : CochainComplex.Minus C) : atComplex F K ⟶ atComplex G K :=
  Functor.whiskerRight (underivedMap τ)
    ((evaluation (CochainComplex.Minus C) (DerivedCategory.Minus D)).obj K)

end FamilyMaps

end Underived

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wC} C]
  [HasDerivedCategory.{wD} D]
  [EnoughProjectives C] {I : Type uI} [Category.{vI} I]
  (F : I ⥤ (C ⥤ D)) [∀ i : I, (F.obj i).Additive]

/-- For abelian `C,D` with enough projectives in `C` and chosen derived categories of `C,D`, an
arbitrary parameter family with additive `Fᵢ`
induces the family of left derived functors and induced derived natural transformations. -/
def derived : I ⥤ (DerivedCategory.Minus C ⥤ DerivedCategory.Minus D) where
  obj i := (F.obj i).leftDerivedFunctorMinus
  map f := (F.map f).leftDerivedFunctorMinus
  map_id i := by
    rw [F.map_id]
    simp only [NatTrans.leftDerivedFunctorMinus, LeftDerivedMinus.underivedMap,
      LeftDerivedMinus.underived,
      NatTrans.mapCochainComplexMinus_id, Functor.whiskerRight_id']
    exact Functor.leftDerivedNatTrans_id (F.obj i).leftDerivedFunctorMinus
      (F.obj i).leftDerivedFunctorMinusCounit (CochainComplex.Minus.quasiIso C)
  map_comp f g := by
    rw [F.map_comp]
    dsimp only [NatTrans.leftDerivedFunctorMinus, LeftDerivedMinus.underivedMap]
    rw [NatTrans.mapCochainComplexMinus_comp, Functor.whiskerRight_comp]
    symm
    apply Functor.leftDerivedNatTrans_comp

/-- For abelian `C,D` with enough projectives in `C` and chosen derived categories of `C,D`, a
family of additive `Fᵢ` induces the bifunctor
with value `LFᵢ(X)` at `(i,X)`. -/
def bifunctor : I × DerivedCategory.Minus C ⥤ DerivedCategory.Minus D :=
  Functor.uncurry.obj (derived F)

section FamilyMaps

variable {F} {G : I ⥤ (C ⥤ D)} [∀ i : I, (G.obj i).Additive]

/-- For abelian `C,D` with enough projectives in `C` and chosen derived categories of `C,D`, a
transformation between families with additive objects
induces a transformation of their left derived families. -/
def derivedMap (τ : F ⟶ G) : derived F ⟶ derived G where
  app i := (τ.app i).leftDerivedFunctorMinus
  naturality {i j} f := by
    dsimp only [derived, NatTrans.leftDerivedFunctorMinus]
    rw [Functor.leftDerivedNatTrans_comp, Functor.leftDerivedNatTrans_comp]
    congr 1
    dsimp only [LeftDerivedMinus.underivedMap, LeftDerivedMinus.underived]
    rw [← Functor.whiskerRight_comp, ← NatTrans.mapCochainComplexMinus_comp,
      τ.naturality f, NatTrans.mapCochainComplexMinus_comp, Functor.whiskerRight_comp]

end FamilyMaps

/-- For abelian `C,D` with enough projectives in `C`, chosen derived categories of `C,D`, and a
family of additive `Fᵢ`, evaluation of its left
derived family at a bounded-above derived object. -/
def atObject (X : DerivedCategory.Minus C) : I ⥤ DerivedCategory.Minus D :=
  (derived F).flip.obj X

/-- For abelian `C,D` with enough projectives in `C`, chosen derived categories of `C,D`, and a
family of additive `Fᵢ`, the family of counits,
natural in both parameter maps and complex maps. -/
def counit : DerivedCategory.Minus.Q C ⋙ (derived F).flip ⟶ (underived F).flip where
  app K :=
    { app i := (F.obj i).leftDerivedFunctorMinusCounit.app K
      naturality {i j} f :=
        Functor.leftDerivedNatTrans_app _ _ _ _ _
          (LeftDerivedMinus.underivedMap (F.map f)) K }
  naturality {K L} f := by
    apply NatTrans.ext
    funext i
    exact (F.obj i).leftDerivedFunctorMinusCounit.naturality f

section CounitFamilyMaps

variable {F} {G : I ⥤ (C ⥤ D)} [∀ i : I, (G.obj i).Additive]

/-- For abelian `C,D` with enough projectives in `C`, chosen derived categories of `C,D`, and
additive parameter families, evaluation of an
induced transformation of left derived families. -/
def mapAtObject (τ : F ⟶ G) (X : DerivedCategory.Minus C) : atObject F X ⟶ atObject G X :=
  Functor.whiskerRight (derivedMap τ)
    ((evaluation (DerivedCategory.Minus C) (DerivedCategory.Minus D)).obj X)

/-- For abelian `C,D` with enough projectives in `C`, chosen derived categories of `C,D`, and
additive parameter families, an induced transformation
commutes with their evaluated left derived counits. -/
theorem mapAtObject_counit (τ : F ⟶ G) (K : CochainComplex.Minus C) :
    mapAtObject τ ((DerivedCategory.Minus.Q C).obj K) ≫ (counit G).app K =
      (counit F).app K ≫ mapAtComplex τ K := by
  apply NatTrans.ext
  funext i
  change ((τ.app i).leftDerivedFunctorMinus).app ((DerivedCategory.Minus.Q C).obj K) ≫
      (G.obj i).leftDerivedFunctorMinusCounit.app K =
    (F.obj i).leftDerivedFunctorMinusCounit.app K ≫
      (LeftDerivedMinus.underivedMap (τ.app i)).app K
  exact Functor.leftDerivedNatTrans_app _ _ _ _ _
    (LeftDerivedMinus.underivedMap (τ.app i)) K

end CounitFamilyMaps

/-- For abelian `C,D` with enough projectives in `C`, chosen derived categories of `C,D`, and a
family of additive `Fᵢ`, a bounded-above complex `K`
of projective terms gives a parameter-natural isomorphism `LFᵢ(Q_C K) ≅ Q_D(FᵢK)`. -/
def computationIso (K : CochainComplex.Minus C) [∀ n : ℤ, Projective (K.obj.X n)] :
    atObject F ((DerivedCategory.Minus.Q C).obj K) ≅ atComplex F K := by
  have hIso : IsIso ((counit F).app K) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun i =>
      (F.obj i).leftDerivedFunctorMinusCounit_isIso_of_projective K
  exact @CategoryTheory.asIso _ _ _ _ ((counit F).app K) hIso

end DerivedCategory.LeftDerivedMinusFamily

end
