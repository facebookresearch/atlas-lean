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
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Original lower-universe grounds in the canonical ring-arrow resolution

The native arrow category uses the stable algebra carrier world. The
original ground k may have an independent smaller universe. Lift only
that ground: the original arrow ULift k→A sends r to algebraMap k A r.down
and retains the original algebra carrier and maps.

Native polynomial coefficient equivalence gives the actual one-step
comonad comparison k[A]≅(ULift k)[A]. Original coefficient/variable
equations prove its naturality, counit and comultiplication laws. The
general earned comonad/functor provider therefore constructs the whole
augmented natural isomorphism to the ring-arrow resolution. The original
fixed-ground polynomial objects and k-differentials remain available.
No resolution comparison or universe/coherence certificate is input.

This removes the same-ground-height restriction of the earlier primitive
fixed-ground instance. Transport between independently sized original
algebra carriers and the resulting cotangent/derived comparison remain
further layers. References: Stacks Project92.6--92.7 and native polynomial
map equivalence.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace CommAlgCat.PolynomialRingArrowLiftedGround

variable (k : Type u) [CommRing k]

/-- Lift only the original ground; retain the actual original algebra carrier. -/
def toArrow : CommAlgCat.{max u v} k ⥤ Arrow CommRingCat.{max u v} where
  obj A := Arrow.mk (CommRingCat.ofHom
    ((algebraMap k A).comp
      (ULift.ringEquiv (R := k) : ULift.{max u v} k ≃+* k).toRingHom))
  map {A B} f := Arrow.homMk (𝟙 (CommRingCat.of (ULift.{max u v} k)))
    ((forget₂ (CommAlgCat.{max u v} k) CommRingCat.{max u v}).map f) (by
      apply CommRingCat.hom_ext
      ext r
      change algebraMap k B r.down = f.hom (algebraMap k A r.down)
      exact (f.hom.commutes r.down).symm)
  map_id A := by
    apply Arrow.hom_ext
    · rfl
    · exact (forget₂ (CommAlgCat.{max u v} k) CommRingCat.{max u v}).map_id A
  map_comp f g := by
    apply Arrow.hom_ext
    · exact (Category.id_comp _).symm
    · exact (forget₂ (CommAlgCat.{max u v} k) CommRingCat.{max u v}).map_comp f g

/-- Native polynomial coefficient equivalence is the actual primitive component. -/
def comonadFunctorIso :
    (CommAlgCat.polynomialComonad.{u, v} k).toFunctor ⋙ toArrow k ≅
      toArrow k ⋙ PolynomialRingArrow.polynomialComonad.toFunctor :=
  NatIso.ofComponents
    (fun A => by
      change Arrow.mk (CommRingCat.ofHom ((algebraMap k (MvPolynomial A k)).comp
          (ULift.ringEquiv (R := k)).toRingHom)) ≅
        Arrow.mk (CommRingCat.ofHom
          (MvPolynomial.C : ULift.{max u v} k →+* MvPolynomial A (ULift.{max u v} k)))
      exact Arrow.isoMk (Iso.refl (CommRingCat.of (ULift.{max u v} k)))
        ((MvPolynomial.mapEquiv A (ULift.ringEquiv (R := k)).symm).toCommRingCatIso) (by
          apply CommRingCat.hom_ext
          apply RingHom.ext
          intro r
          change MvPolynomial.C r = MvPolynomial.map
            (ULift.ringEquiv (R := k)).symm.toRingHom (MvPolynomial.C r.down)
          exact (MvPolynomial.map_C (ULift.ringEquiv (R := k)).symm.toRingHom r.down).symm))
    (by
      intro A B f
      apply Arrow.hom_ext
      · change (𝟙 (CommRingCat.of (ULift.{max u v} k))) ≫ (𝟙 _) =
          (𝟙 _) ≫ (𝟙 _)
        exact (Category.id_comp _).trans (Category.id_comp _).symm
      · apply CommRingCat.hom_ext
        apply MvPolynomial.ringHom_ext
        · intro r
          change MvPolynomial.map (ULift.ringEquiv (R := k)).symm.toRingHom
              (MvPolynomial.rename (fun a : A => f.hom a) (MvPolynomial.C r)) =
            PolynomialRingArrow.polynomialMap (RingHom.id (ULift.{max u v} k))
              (fun a : A => f.hom a)
              (MvPolynomial.map (ULift.ringEquiv (R := k)).symm.toRingHom (MvPolynomial.C r))
          have hL := congrArg (MvPolynomial.map (ULift.ringEquiv (R := k)).symm.toRingHom)
            (MvPolynomial.rename_C (fun a : A => f.hom a) r)
          have hm := MvPolynomial.map_C (σ := B)
            ((ULift.ringEquiv (R := k) : ULift.{max u v} k ≃+* k).symm.toRingHom) r
          have hR := congrArg
            (fun p : MvPolynomial A (ULift.{max u v} k) =>
              PolynomialRingArrow.polynomialMap (RingHom.id (ULift.{max u v} k))
                (fun a : A => f.hom a) p)
            (MvPolynomial.map_C (σ := A)
              ((ULift.ringEquiv (R := k) : ULift.{max u v} k ≃+* k).symm.toRingHom) r)
          exact (hL.trans hm).trans
            ((PolynomialRingArrow.polynomialMap_C (RingHom.id (ULift.{max u v} k))
              (fun a : A => f.hom a) ((ULift.ringEquiv (R := k)).symm r)).symm.trans hR.symm)
        · intro a
          let a' : A := a
          change MvPolynomial.map (ULift.ringEquiv (R := k)).symm.toRingHom
              (MvPolynomial.rename (fun a : A => f.hom a) (MvPolynomial.X a')) =
            PolynomialRingArrow.polynomialMap (RingHom.id (ULift.{max u v} k))
              (fun a : A => f.hom a)
              (MvPolynomial.map (ULift.ringEquiv (R := k)).symm.toRingHom (MvPolynomial.X a'))
          rw [MvPolynomial.rename_X, MvPolynomial.map_X, MvPolynomial.map_X,
            PolynomialRingArrow.polynomialMap_X])

/-- Evaluation retains the original ground/algebra map through the actual coefficient lift. -/
@[reassoc]
theorem counit_compatibility (A : CommAlgCat.{max u v} k) :
    (comonadFunctorIso k).hom.app A ≫
      PolynomialRingArrow.polynomialComonad.ε.app ((toArrow k).obj A) =
        (toArrow k).map ((CommAlgCat.polynomialComonad.{u, v} k).ε.app A) := by
  apply Arrow.hom_ext
  · change (𝟙 (CommRingCat.of (ULift.{max u v} k))) ≫ (𝟙 _) = 𝟙 _
    exact Category.id_comp _
  · apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change MvPolynomial.eval₂Hom
          ((algebraMap k A).comp (ULift.ringEquiv (R := k)).toRingHom) (fun a : A => a)
          (MvPolynomial.map (ULift.ringEquiv (R := k)).symm.toRingHom (MvPolynomial.C r)) =
        MvPolynomial.aeval (fun a : A => a) (MvPolynomial.C r)
      rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C]
      rfl
    · intro a
      let a' : A := a
      change MvPolynomial.eval₂Hom
          ((algebraMap k A).comp (ULift.ringEquiv (R := k)).toRingHom) (fun a : A => a)
          (MvPolynomial.map (ULift.ringEquiv (R := k)).symm.toRingHom (MvPolynomial.X a')) =
        MvPolynomial.aeval (fun a : A => a) (MvPolynomial.X a')
      rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]

/-- Original formal-variable insertion commutes with the earned polynomial coefficient equivalence. -/
@[reassoc]
theorem comultiplication_compatibility (A : CommAlgCat.{max u v} k) :
    (comonadFunctorIso k).hom.app A ≫
      PolynomialRingArrow.polynomialComonad.δ.app ((toArrow k).obj A) =
        (toArrow k).map ((CommAlgCat.polynomialComonad.{u, v} k).δ.app A) ≫
          (comonadFunctorIso k).hom.app ((CommAlgCat.polynomialComonad.{u, v} k).obj A) ≫
            PolynomialRingArrow.polynomialComonad.map ((comonadFunctorIso k).hom.app A) := by
  apply Arrow.hom_ext
  · change (𝟙 (CommRingCat.of (ULift.{max u v} k))) ≫ (𝟙 _) = (𝟙 _) ≫ (𝟙 _) ≫ (𝟙 _)
    simp only [Category.id_comp]
  · apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      let up := (ULift.ringEquiv (R := k)).symm.toRingHom
      change PolynomialRingArrow.polynomialMap (RingHom.id (ULift.{max u v} k))
          (fun a : A => MvPolynomial.X a)
          (MvPolynomial.map up (MvPolynomial.C r)) =
        PolynomialRingArrow.polynomialMap (RingHom.id (ULift.{max u v} k))
          (fun p : MvPolynomial A k => MvPolynomial.map up p)
          (MvPolynomial.map up (MvPolynomial.rename (fun a : A => MvPolynomial.X a)
            (MvPolynomial.C r)))
      rw [MvPolynomial.map_C, PolynomialRingArrow.polynomialMap_C,
        MvPolynomial.rename_C, MvPolynomial.map_C, PolynomialRingArrow.polynomialMap_C]
      all_goals rfl
    · intro a
      let a' : A := a
      let up := (ULift.ringEquiv (R := k)).symm.toRingHom
      change PolynomialRingArrow.polynomialMap (RingHom.id (ULift.{max u v} k))
          (fun a : A => MvPolynomial.X a)
          (MvPolynomial.map up (MvPolynomial.X a')) =
        PolynomialRingArrow.polynomialMap (RingHom.id (ULift.{max u v} k))
          (fun p : MvPolynomial A k => MvPolynomial.map up p)
          (MvPolynomial.map up (MvPolynomial.rename (fun a : A => MvPolynomial.X a)
            (MvPolynomial.X a')))
      rw [MvPolynomial.map_X, PolynomialRingArrow.polynomialMap_X,
        MvPolynomial.rename_X, MvPolynomial.map_X, PolynomialRingArrow.polynomialMap_X,
        MvPolynomial.map_X]

/-- Original native components construct the actual independent-ground functor/comonad map. -/
def comonadFunctorHom :
    Comonad.FunctorHom (CommAlgCat.polynomialComonad.{u, v} k)
      PolynomialRingArrow.polynomialComonad (toArrow k) where
  map := (comonadFunctorIso k).hom
  counit A := counit_compatibility k A
  comultiplication A := comultiplication_compatibility k A

/-- The whole original polynomial resolution is naturally the same actual lifted-ground arrow model. -/
def resolutionNatIso :
    polynomialResolutionFunctor.{u, v} k ⋙
      (SimplicialObject.Augmented.whiskering (CommAlgCat.{max u v} k)
        (Arrow CommRingCat.{max u v})).obj (toArrow k) ≅
          toArrow k ⋙ PolynomialRingArrow.resolutionFunctor := by
  letI : IsIso (comonadFunctorHom k).map := (comonadFunctorIso k).isIso_hom
  exact Comonad.FunctorHom.resolutionAugmentedNatIso (comonadFunctorHom k)

end CommAlgCat.PolynomialRingArrowLiftedGround

end
