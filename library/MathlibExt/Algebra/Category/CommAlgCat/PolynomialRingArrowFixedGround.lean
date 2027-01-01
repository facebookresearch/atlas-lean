/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.PolynomialRingArrow
public import MathlibExt.Algebra.Category.CommAlgCat.PolynomialResolution
public import MathlibExt.CategoryTheory.Comonad.FunctorHom

/-!
# Fixed-ground compatibility of the actual ring-arrow polynomial comonad

The native commutative k-algebra category maps to actual ring arrows by its
original structural maps. The variable-ground free polynomial comonad on
ring arrows restricts to the same actual free polynomial k-algebra functor.
The coefficient/variable components construct the natural comparison; the
original evaluation counit and formal-variable comultiplication obey the
actual comparison equations.

These are intrinsic functor/comonad compatibility laws, constructed from
the native polynomial maps. No comparison of desired resolution complexes
is an input. Native power/data conversion gives the whole augmented
comparison, natural in original algebra maps. Cotangent/derived ground-map
transport remains a separate next provider.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w

namespace CommAlgCat.PolynomialRingArrowFixedGround

variable (k : Type w) [CommRing k]

/-- The original commutative k-algebra structural map is an actual ring arrow. -/
def toArrow : CommAlgCat.{w} k ⥤ Arrow CommRingCat.{w} where
  obj A := Arrow.mk (CommRingCat.ofHom (algebraMap k A))
  map {A B} f := Arrow.homMk (𝟙 (CommRingCat.of k))
    ((forget₂ (CommAlgCat.{w} k) CommRingCat.{w}).map f) (by
      apply CommRingCat.hom_ext
      ext r
      change algebraMap k B r = f.hom (algebraMap k A r)
      exact (f.hom.commutes r).symm)
  map_id A := by
    apply Arrow.hom_ext
    · rfl
    · exact (forget₂ (CommAlgCat.{w} k) CommRingCat.{w}).map_id A
  map_comp f g := by
    apply Arrow.hom_ext
    · exact (Category.id_comp _).symm
    · exact (forget₂ (CommAlgCat.{w} k) CommRingCat.{w}).map_comp f g

/-- The actual fixed-ground and variable-ground polynomial functors agree naturally. -/
def comonadFunctorIso :
    (CommAlgCat.polynomialComonad.{w, 0} k).toFunctor ⋙ toArrow k ≅
      toArrow k ⋙ PolynomialRingArrow.polynomialComonad.toFunctor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    apply Arrow.hom_ext
    · rfl
    · apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro r
        change MvPolynomial.rename (fun a : A => f.hom a) (MvPolynomial.C r) =
          PolynomialRingArrow.polynomialMap (RingHom.id k) (fun a : A => f.hom a)
            (MvPolynomial.C r)
        rw [MvPolynomial.rename_C, PolynomialRingArrow.polynomialMap_C]
        rfl
      · intro a
        let a' : A := a
        change MvPolynomial.rename (fun a : A => f.hom a) (MvPolynomial.X a') =
          PolynomialRingArrow.polynomialMap (RingHom.id k) (fun a : A => f.hom a)
            (MvPolynomial.X a')
        exact (MvPolynomial.rename_X (fun a : A => f.hom a) a').trans
          (PolynomialRingArrow.polynomialMap_X (RingHom.id k) (fun a : A => f.hom a) a').symm)

/-- The actual evaluation counits obey the intrinsic comparison equation. -/
@[reassoc]
theorem counit_compatibility (A : CommAlgCat.{w} k) :
    (toArrow k).map ((CommAlgCat.polynomialComonad.{w, 0} k).ε.app A) =
      (comonadFunctorIso k).hom.app A ≫
        PolynomialRingArrow.polynomialComonad.ε.app ((toArrow k).obj A) := by
  change (toArrow k).map ((CommAlgCat.polynomialComonad.{w, 0} k).ε.app A) =
    (𝟙 _) ≫ PolynomialRingArrow.polynomialComonad.ε.app ((toArrow k).obj A)
  rw [Category.id_comp]
  apply Arrow.hom_ext
  · rfl
  · apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change MvPolynomial.aeval (fun a : A => a) (MvPolynomial.C r) =
        MvPolynomial.eval₂Hom (algebraMap k A) (fun a : A => a) (MvPolynomial.C r)
      rw [MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C]
    · intro a
      let a' : A := a
      change MvPolynomial.aeval (fun a : A => a) (MvPolynomial.X a') =
        MvPolynomial.eval₂Hom (algebraMap k A) (fun a : A => a) (MvPolynomial.X a')
      rw [MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X']

/-- The original formal-variable comultiplications obey the actual comparison law. -/
@[reassoc]
theorem comultiplication_compatibility (A : CommAlgCat.{w} k) :
    (toArrow k).map ((CommAlgCat.polynomialComonad.{w, 0} k).δ.app A) ≫
        (comonadFunctorIso k).hom.app ((CommAlgCat.polynomialComonad.{w, 0} k).obj A) ≫
      PolynomialRingArrow.polynomialComonad.map ((comonadFunctorIso k).hom.app A) =
        (comonadFunctorIso k).hom.app A ≫
          PolynomialRingArrow.polynomialComonad.δ.app ((toArrow k).obj A) := by
  apply Arrow.hom_ext
  · change (𝟙 (CommRingCat.of k)) ≫ (𝟙 _) ≫ (𝟙 _) = (𝟙 _) ≫ (𝟙 _)
    simp only [Category.id_comp]
  · apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change PolynomialRingArrow.polynomialMap (RingHom.id k)
          (id : MvPolynomial A k → MvPolynomial A k)
          (MvPolynomial.rename (fun a : A => (MvPolynomial.X a : MvPolynomial A k)) (MvPolynomial.C r)) =
        PolynomialRingArrow.polynomialMap (RingHom.id k)
          (fun a : A => (MvPolynomial.X a : MvPolynomial A k)) (MvPolynomial.C r)
      rw [MvPolynomial.rename_C, PolynomialRingArrow.polynomialMap_C,
        PolynomialRingArrow.polynomialMap_C]
    · intro a
      let a' : A := a
      change PolynomialRingArrow.polynomialMap (RingHom.id k)
          (id : MvPolynomial A k → MvPolynomial A k)
          (MvPolynomial.rename (fun a : A => (MvPolynomial.X a : MvPolynomial A k)) (MvPolynomial.X a')) =
        PolynomialRingArrow.polynomialMap (RingHom.id k)
          (fun a : A => (MvPolynomial.X a : MvPolynomial A k)) (MvPolynomial.X a')
      rw [MvPolynomial.rename_X, PolynomialRingArrow.polynomialMap_X,
        PolynomialRingArrow.polynomialMap_X]
      rfl

/-- The actual fixed-ground components construct the intrinsic functor/comonad morphism. -/
def comonadFunctorHom :
    Comonad.FunctorHom (CommAlgCat.polynomialComonad.{w, 0} k)
      PolynomialRingArrow.polynomialComonad (toArrow k) where
  map := (comonadFunctorIso k).hom
  counit A := (counit_compatibility k A).symm
  comultiplication A := (comultiplication_compatibility k A).symm

/-- All powers and original simplicial operators now give the genuine fixed-ground model comparison. -/
def resolutionComparison (A : CommAlgCat.{w} k) :
    ((SimplicialObject.Augmented.whiskering (CommAlgCat.{w} k) (Arrow CommRingCat.{w})).obj
        (toArrow k)).obj (CommAlgCat.polynomialResolution.{w, 0} k A) ⟶
      PolynomialRingArrow.resolutionFunctor.obj ((toArrow k).obj A) :=
  (comonadFunctorHom k).resolutionAugmentedComparison A

/-- The comparison is actually invertible, computed from the native fixed-ground components. -/
def resolutionIso (A : CommAlgCat.{w} k) :
    ((SimplicialObject.Augmented.whiskering (CommAlgCat.{w} k) (Arrow CommRingCat.{w})).obj
        (toArrow k)).obj (CommAlgCat.polynomialResolution.{w, 0} k A) ≅
      PolynomialRingArrow.resolutionFunctor.obj ((toArrow k).obj A) := by
  letI : IsIso (comonadFunctorHom k).map := (comonadFunctorIso k).isIso_hom
  exact (comonadFunctorHom k).resolutionAugmentedIso A

/-- The original algebra maps commute with the whole actual fixed-ground resolution comparison. -/
@[reassoc]
theorem resolutionComparison_naturality {A B : CommAlgCat.{w} k} (g : A ⟶ B) :
    ((SimplicialObject.Augmented.whiskering (CommAlgCat.{w} k) (Arrow CommRingCat.{w})).obj
        (toArrow k)).map ((CommAlgCat.polynomialResolutionFunctor.{w, 0} k).map g) ≫
          resolutionComparison k B =
      resolutionComparison k A ≫ PolynomialRingArrow.resolutionFunctor.map ((toArrow k).map g) :=
  (comonadFunctorHom k).resolutionAugmentedComparison_naturality g

/-- The fixed-ground polynomial and variable-ground ring-arrow resolutions agree as whole functors. -/
def resolutionNatIso :
    CommAlgCat.polynomialResolutionFunctor.{w, 0} k ⋙
      (SimplicialObject.Augmented.whiskering (CommAlgCat.{w} k) (Arrow CommRingCat.{w})).obj
        (toArrow k) ≅
      toArrow k ⋙ PolynomialRingArrow.resolutionFunctor := by
  letI : IsIso (comonadFunctorHom k).map := (comonadFunctorIso k).isIso_hom
  exact (comonadFunctorHom k).resolutionAugmentedNatIso

end CommAlgCat.PolynomialRingArrowFixedGround

end
