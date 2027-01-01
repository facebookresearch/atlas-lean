/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- SOURCE-ONLY PROPOSAL. Lean elaboration, kernel checks and tests are UNEXECUTED.
module

public import MathlibExt.Algebra.Category.CommAlgCat.PolynomialGroundTransport
public import MathlibExt.CategoryTheory.Comonad.FunctorHom.PowerCoordinates

/-!
# Polynomial coordinates of the original canonical ground-square maps

The original degree maps are the existing PolynomialGroundTransport.ringMap.
The original qth power map is only reindexed: power zero is the original
point square, and each positive power is the same original resolutionMap
component. No second power functor or replacement coefficient model is built.

The native fixed-ground power comparison and the canonical successor-object
isomorphism compute generator transport. Native polynomialMap_X and inverse
laws give the actual generator equation in every degree. The already earned
ground square computes every original coefficient image. Polynomial
extensionality then identifies the whole actual map in the existing
polynomialResolutionObjIso coordinates.

The native arrow category uses one common carrier world. Existing explicit
ULift adapters accept independent originals; actual tower grounds P_p and K
already inhabit their explicit common model world. No Small, field, flatness,
cofibrancy, contraction, comparison or desired naturality certificate is input.
Every declaration in this source proposal is UNEXECUTED.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe w

namespace CommAlgCat.PolynomialGroundTransport

open PolynomialRingArrowFixedGround

variable (k : Type w) [CommRing k] (A : CommAlgCat.{w} k)

/-- The original intrinsic comparison of the existing fixed-ground and arrow powers. -/
def fixedGroundPowerIso (q : ℕ) :
    (toArrow k).obj ((polynomialPower.{w, 0} k q).obj A) ≅
      (Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) q).obj ((toArrow k).obj A) := by
  letI : IsIso (comonadFunctorHom k).map := (comonadFunctorIso k).isIso_hom
  letI : IsIso (((comonadFunctorHom k).powerComparison q).app A) :=
    (comonadFunctorHom k).powerComparison_isIso q A
  exact asIso (((comonadFunctorHom k).powerComparison q).app A)

/-- The fixed-ground power isomorphism has the native power comparison as its morphism. -/
@[simp]
theorem fixedGroundPowerIso_hom (q : ℕ) :
    (fixedGroundPowerIso k A q).hom =
      ((comonadFunctorHom k).powerComparison q).app A := rfl

/-- At power zero, the fixed-ground power isomorphism is the identity on the original ring arrow. -/
@[simp]
theorem fixedGroundPowerIso_zero :
    fixedGroundPowerIso k A 0 = Iso.refl ((toArrow k).obj A) := by
  apply Iso.ext
  rfl

/-- The whole original resolution comparison has exactly its native power component. -/
@[simp]
theorem resolutionIso_hom_left_app (q : ℕ) :
    (resolutionIso k A).hom.left.app (op ⦋q⦌) =
      (fixedGroundPowerIso k A (q + 1)).hom := by
  change ((comonadFunctorHom k).resolutionSimplicialComparison A).app (op ⦋q⦌) =
    ((comonadFunctorHom k).powerComparison (q + 1)).app A
  exact (comonadFunctorHom k).resolutionSimplicialComparison_app A q

/-- Original fixed-ground polynomial coordinates respect the actual native power comparison. -/
@[reassoc]
theorem fixedGroundPowerIso_polynomialCoordinates (q : ℕ) :
    (fixedGroundPowerIso k A (q + 1)).hom ≫
        (Comonad.comonadPowSuccObjIso (PolynomialRingArrow.polynomialComonad.{w}) q ((toArrow k).obj A)).hom =
      (toArrow k).map (polynomialPowerObjIso.{w, 0} k q A).hom ≫
        (PolynomialRingArrow.polynomialComonad.{w}).map (fixedGroundPowerIso k A q).hom := by
  have h := (comonadFunctorHom k).powerComparison_comonadPowSuccObjIso q A
  change (fixedGroundPowerIso k A (q + 1)).hom ≫
      (Comonad.comonadPowSuccObjIso (PolynomialRingArrow.polynomialComonad.{w}) q ((toArrow k).obj A)).hom =
    (toArrow k).map (polynomialPowerObjIso.{w, 0} k q A).hom ≫ 𝟙 _ ≫
      (PolynomialRingArrow.polynomialComonad.{w}).map (fixedGroundPowerIso k A q).hom at h
  simpa only [Category.comp_id, Category.id_comp] using! h

variable {k A} {K : Type w} [CommRing K] {B : CommAlgCat.{w} K}

/-- Reindex only the original point square and the original positive resolution components. -/
def powerSquare (f : (toArrow k).obj A ⟶ (toArrow K).obj B) :
    (q : ℕ) →
      (toArrow k).obj ((polynomialPower.{w, 0} k q).obj A) ⟶
        (toArrow K).obj ((polynomialPower.{w, 0} K q).obj B)
  | 0 => f
  | q + 1 => (resolutionMap f).left.app (op ⦋q⦌)

/-- The underlying original native power map, with no new power construction. -/
def powerRingMap (f : (toArrow k).obj A ⟶ (toArrow K).obj B) (q : ℕ) :
    (polynomialPower.{w, 0} k q).obj A →+*
      (polynomialPower.{w, 0} K q).obj B :=
  (powerSquare f q).right.hom

/-- The zeroth power ring map is the right-hand component of the original arrow square. -/
@[simp]
theorem powerRingMap_zero (f : (toArrow k).obj A ⟶ (toArrow K).obj B) :
    powerRingMap f 0 = f.right.hom := rfl

/-- The successor power ring map is the resolution ring map in the corresponding simplicial degree. -/
@[simp]
theorem powerRingMap_succ (f : (toArrow k).obj A ⟶ (toArrow K).obj B) (q : ℕ) :
    powerRingMap f (q + 1) = ringMap f (op ⦋q⦌) := rfl

/-- The existing original power maps commute with their actual intrinsic comparisons. -/
@[reassoc]
theorem powerSquare_comparison
    (f : (toArrow k).obj A ⟶ (toArrow K).obj B) (q : ℕ) :
    (fixedGroundPowerIso k A q).hom ≫
        (Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) q).map f =
      powerSquare f q ≫ (fixedGroundPowerIso K B q).hom := by
  cases q with
  | zero =>
    change 𝟙 _ ≫ f = f ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  | succ q =>
    have h : (resolutionIso k A).hom ≫
        PolynomialRingArrow.resolutionFunctor.map f =
      resolutionMap f ≫ (resolutionIso K B).hom := by
      dsimp only [resolutionMap]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hq := congrArg (fun m => m.left.app (op ⦋q⦌)) h
    change (resolutionIso k A).hom.left.app (op ⦋q⦌) ≫
        (Comonad.resolutionHom (PolynomialRingArrow.polynomialComonad.{w}) f).left.app (op ⦋q⦌) =
      (resolutionMap f).left.app (op ⦋q⦌) ≫
        (resolutionIso K B).hom.left.app (op ⦋q⦌) at hq
    rw [resolutionIso_hom_left_app, resolutionIso_hom_left_app,
      Comonad.resolutionHom_left_app] at hq
    exact hq

/-- Private coordinates on the existing native arrow power, used only to transport original generators. -/
private def arrowGenerator (q : ℕ) (P : Arrow CommRingCat.{w})
    (x : ((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) q).obj P).right) :
    ((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) (q + 1)).obj P).right :=
  ((Arrow.rightFunc : Arrow CommRingCat.{w} ⥤ CommRingCat.{w}).mapIso
    (Comonad.comonadPowSuccObjIso (PolynomialRingArrow.polynomialComonad.{w}) q P)).inv (MvPolynomial.X x)

private theorem arrowGenerator_naturality (q : ℕ)
    {P Q : Arrow CommRingCat.{w}} (f : P ⟶ Q)
    (x : ((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) q).obj P).right) :
    ((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) (q + 1)).map f).right.hom
        (arrowGenerator q P x) =
      arrowGenerator q Q (((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) q).map f).right.hom x) := by
  let eP := (Arrow.rightFunc : Arrow CommRingCat.{w} ⥤ CommRingCat.{w}).mapIso
    (Comonad.comonadPowSuccObjIso (PolynomialRingArrow.polynomialComonad.{w}) q P)
  let eQ := (Arrow.rightFunc : Arrow CommRingCat.{w} ⥤ CommRingCat.{w}).mapIso
    (Comonad.comonadPowSuccObjIso (PolynomialRingArrow.polynomialComonad.{w}) q Q)
  apply (show Function.Injective eQ.hom from
    Function.LeftInverse.injective (fun y => CommRingCat.inv_hom_apply eQ y))
  change eQ.hom
      (((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) (q + 1)).map f).right.hom
        (arrowGenerator q P x)) =
    eQ.hom (eQ.inv
      (MvPolynomial.X (((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) q).map f).right.hom x)))
  have h := congrArg (fun m => m.right.hom (arrowGenerator q P x))
    (Comonad.comonadPowSuccObjIso_naturality (PolynomialRingArrow.polynomialComonad.{w}) q f)
  change eQ.hom
      (((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) (q + 1)).map f).right.hom
        (arrowGenerator q P x)) =
    ((PolynomialRingArrow.polynomialComonad.{w}).map
      ((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) q).map f)).right.hom
      (eP.hom (eP.inv (MvPolynomial.X x))) at h
  have hX :
      ((PolynomialRingArrow.polynomialComonad.{w}).map
        ((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) q).map f)).right.hom
          (MvPolynomial.X x) =
        MvPolynomial.X
          (((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) q).map f).right.hom x) := by
    change PolynomialRingArrow.polynomialMap
      ((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) q).map f).left.hom
      (fun y => ((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) q).map f).right.hom y)
      (MvPolynomial.X x) =
      MvPolynomial.X (((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) q).map f).right.hom x)
    exact PolynomialRingArrow.polynomialMap_X _ _ x
  exact h.trans
    ((congrArg
      ((PolynomialRingArrow.polynomialComonad.{w}).map
        ((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) q).map f)).right.hom
      (CommRingCat.hom_inv_apply eP (MvPolynomial.X x))).trans
        (hX.trans
          (CommRingCat.hom_inv_apply eQ
            (MvPolynomial.X
              (((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) q).map f).right.hom x))).symm))

private theorem fixedGroundPowerIso_generator
    (k : Type w) [CommRing k] (A : CommAlgCat.{w} k) (q : ℕ)
    (x : (polynomialPower.{w, 0} k q).obj A) :
    (fixedGroundPowerIso k A (q + 1)).hom.right.hom
        (polynomialResolutionGenerator.{w, 0} k A q x) =
      arrowGenerator q ((toArrow k).obj A)
        ((fixedGroundPowerIso k A q).hom.right.hom x) := by
  let e := (Arrow.rightFunc : Arrow CommRingCat.{w} ⥤ CommRingCat.{w}).mapIso
    (Comonad.comonadPowSuccObjIso (PolynomialRingArrow.polynomialComonad.{w}) q ((toArrow k).obj A))
  apply (show Function.Injective e.hom from
    Function.LeftInverse.injective (fun y => CommRingCat.inv_hom_apply e y))
  change e.hom
      ((fixedGroundPowerIso k A (q + 1)).hom.right.hom
        (polynomialResolutionGenerator.{w, 0} k A q x)) =
    e.hom (e.inv (MvPolynomial.X ((fixedGroundPowerIso k A q).hom.right.hom x)))
  have h := congrArg
    (fun m => m.right.hom (polynomialResolutionGenerator.{w, 0} k A q x))
    (fixedGroundPowerIso_polynomialCoordinates k A q)
  change e.hom
      ((fixedGroundPowerIso k A (q + 1)).hom.right.hom
        (polynomialResolutionGenerator.{w, 0} k A q x)) =
    ((PolynomialRingArrow.polynomialComonad.{w}).map (fixedGroundPowerIso k A q).hom).right.hom
      ((polynomialPowerObjIso.{w, 0} k q A).hom.hom
        (polynomialResolutionGenerator.{w, 0} k A q x)) at h
  have hX : (polynomialPowerObjIso.{w, 0} k q A).hom.hom
      (polynomialResolutionGenerator.{w, 0} k A q x) = MvPolynomial.X x := by
    simpa only [polynomialResolutionObjIso_hom] using!
      polynomialResolutionObjIso_hom_generator.{w, 0} k A q x
  have hMap : ((PolynomialRingArrow.polynomialComonad.{w}).map
      (fixedGroundPowerIso k A q).hom).right.hom (MvPolynomial.X x) =
        MvPolynomial.X ((fixedGroundPowerIso k A q).hom.right.hom x) :=
    PolynomialRingArrow.polynomialMap_X _ _ x
  exact h.trans
    ((congrArg ((PolynomialRingArrow.polynomialComonad.{w}).map
      (fixedGroundPowerIso k A q).hom).right.hom hX).trans
        (hMap.trans
          (CommRingCat.hom_inv_apply e
            (MvPolynomial.X ((fixedGroundPowerIso k A q).hom.right.hom x))).symm))

/-- Every original native power map sends the actual canonical generator to its actual lower-power image. -/
theorem powerRingMap_generator
    (f : (toArrow k).obj A ⟶ (toArrow K).obj B) (q : ℕ)
    (x : (polynomialPower.{w, 0} k q).obj A) :
    powerRingMap f (q + 1) (polynomialResolutionGenerator.{w, 0} k A q x) =
      polynomialResolutionGenerator.{w, 0} K B q (powerRingMap f q x) := by
  let eB := (Arrow.rightFunc : Arrow CommRingCat.{w} ⥤ CommRingCat.{w}).mapIso
    (fixedGroundPowerIso K B (q + 1))
  apply (show Function.Injective eB.hom from
    Function.LeftInverse.injective (fun y => CommRingCat.inv_hom_apply eB y))
  calc
    eB.hom (powerRingMap f (q + 1)
        (polynomialResolutionGenerator.{w, 0} k A q x)) =
      ((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) (q + 1)).map f).right.hom
        ((fixedGroundPowerIso k A (q + 1)).hom.right.hom
          (polynomialResolutionGenerator.{w, 0} k A q x)) := by
      have h := congrArg
        (fun m => m.right.hom (polynomialResolutionGenerator.{w, 0} k A q x))
        (powerSquare_comparison f (q + 1))
      exact h.symm
    _ = ((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) (q + 1)).map f).right.hom
        (arrowGenerator q ((toArrow k).obj A)
          ((fixedGroundPowerIso k A q).hom.right.hom x)) := by
      rw [fixedGroundPowerIso_generator]
    _ = arrowGenerator q ((toArrow K).obj B)
        (((Comonad.comonadPow (PolynomialRingArrow.polynomialComonad.{w}) q).map f).right.hom
          ((fixedGroundPowerIso k A q).hom.right.hom x)) :=
      arrowGenerator_naturality q f _
    _ = arrowGenerator q ((toArrow K).obj B)
        ((fixedGroundPowerIso K B q).hom.right.hom (powerRingMap f q x)) := by
      have h := congrArg (fun m => m.right.hom x) (powerSquare_comparison f q)
      exact congrArg (arrowGenerator q ((toArrow K).obj B)) h
    _ = eB.hom (polynomialResolutionGenerator.{w, 0} K B q (powerRingMap f q x)) :=
      (fixedGroundPowerIso_generator K B q (powerRingMap f q x)).symm

/-- The existing actual ringMap sends every original canonical generator to that lower-power image. -/
theorem ringMap_generator
    (f : (toArrow k).obj A ⟶ (toArrow K).obj B) (q : ℕ)
    (x : (polynomialPower.{w, 0} k q).obj A) :
    ringMap f (op ⦋q⦌) (polynomialResolutionGenerator.{w, 0} k A q x) =
      polynomialResolutionGenerator.{w, 0} K B q (powerRingMap f q x) :=
  powerRingMap_generator f q x

/-- Every actual coefficient image in the original polynomial-resolution coordinates. -/
theorem ringMap_coefficient
    (f : (toArrow k).obj A ⟶ (toArrow K).obj B) (q : ℕ) (r : k) :
    (polynomialResolutionObjIso.{w, 0} K B q).hom.hom
        (ringMap f (op ⦋q⦌)
          ((polynomialResolutionObjIso.{w, 0} k A q).inv.hom (MvPolynomial.C r))) =
      MvPolynomial.C (f.left.hom r) := by
  have hSource :
      (polynomialResolutionObjIso.{w, 0} k A q).inv.hom (MvPolynomial.C r) =
        algebraMap k ((polynomialResolution.{w, 0} k A).left.obj (op ⦋q⦌)) r := by
    exact (polynomialResolutionObjIso.{w, 0} k A q).inv.hom.commutes r
  have hGround : ringMap f (op ⦋q⦌)
      (algebraMap k ((polynomialResolution.{w, 0} k A).left.obj (op ⦋q⦌)) r) =
    algebraMap K ((polynomialResolution.{w, 0} K B).left.obj (op ⦋q⦌))
      (f.left.hom r) :=
    RingHom.congr_fun (ringMap_ground_commutes f (op ⦋q⦌)) r
  have hTarget : (polynomialResolutionObjIso.{w, 0} K B q).hom.hom
      (algebraMap K ((polynomialResolution.{w, 0} K B).left.obj (op ⦋q⦌))
        (f.left.hom r)) = MvPolynomial.C (f.left.hom r) :=
    (polynomialResolutionObjIso.{w, 0} K B q).hom.hom.commutes (f.left.hom r)
  exact (congrArg (fun z => (polynomialResolutionObjIso.{w, 0} K B q).hom.hom
      (ringMap f (op ⦋q⦌) z)) hSource).trans
    ((congrArg (polynomialResolutionObjIso.{w, 0} K B q).hom.hom hGround).trans hTarget)

/-- Every actual variable image in the original polynomial-resolution coordinates. -/
theorem ringMap_variable
    (f : (toArrow k).obj A ⟶ (toArrow K).obj B) (q : ℕ)
    (x : (polynomialPower.{w, 0} k q).obj A) :
    (polynomialResolutionObjIso.{w, 0} K B q).hom.hom
        (ringMap f (op ⦋q⦌)
          ((polynomialResolutionObjIso.{w, 0} k A q).inv.hom (MvPolynomial.X x))) =
      MvPolynomial.X (powerRingMap f q x) := by
  have hSource :
      (polynomialResolutionObjIso.{w, 0} k A q).inv.hom (MvPolynomial.X x) =
        polynomialResolutionGenerator.{w, 0} k A q x := by
    rw [polynomialResolutionObjIso_inv]
    rfl
  rw [hSource, ringMap_generator]
  exact polynomialResolutionObjIso_hom_generator.{w, 0} K B q (powerRingMap f q x)

/-- The whole original map in the original native polynomial coordinates. -/
def ringMapInPolynomialCoordinates
    (f : (toArrow k).obj A ⟶ (toArrow K).obj B) (q : ℕ) :
    MvPolynomial ((polynomialPower.{w, 0} k q).obj A) k →+*
      MvPolynomial ((polynomialPower.{w, 0} K q).obj B) K :=
  (polynomialResolutionObjIso.{w, 0} K B q).hom.hom.toRingHom.comp
    ((ringMap f (op ⦋q⦌)).comp
      (polynomialResolutionObjIso.{w, 0} k A q).inv.hom.toRingHom)

/-- Native coefficient and generator extensionality identify the actual full map for every q. -/
theorem ringMapInPolynomialCoordinates_eq
    (f : (toArrow k).obj A ⟶ (toArrow K).obj B) (q : ℕ) :
    ringMapInPolynomialCoordinates f q =
      PolynomialRingArrow.polynomialMap (show k →+* K from f.left.hom)
        (fun x : (polynomialPower.{w, 0} k q).obj A => powerRingMap f q x) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact (ringMap_coefficient f q r).trans
      (PolynomialRingArrow.polynomialMap_C (show k →+* K from f.left.hom)
        (fun x : (polynomialPower.{w, 0} k q).obj A => powerRingMap f q x) r).symm
  · intro x
    exact (ringMap_variable f q x).trans
      (PolynomialRingArrow.polynomialMap_X (show k →+* K from f.left.hom)
        (fun x : (polynomialPower.{w, 0} k q).obj A => powerRingMap f q x) x).symm

/-- Original identity squares retain identity maps in all native powers. -/
theorem powerRingMap_id (q : ℕ) :
    powerRingMap (𝟙 ((toArrow k).obj A)) q =
      RingHom.id ((polynomialPower.{w, 0} k q).obj A) := by
  cases q with
  | zero => rfl
  | succ q =>
    exact congrArg (fun m => (m.left.app (op ⦋q⦌)).right.hom)
      (resolutionMap_id (k := k) (A := A))

/-- Original composite squares retain the same native power composites. -/
theorem powerRingMap_comp {K' : Type w} [CommRing K'] {C : CommAlgCat.{w} K'}
    (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    (g : (toArrow K).obj B ⟶ (toArrow K').obj C) (q : ℕ) :
    powerRingMap (f ≫ g) q = (powerRingMap g q).comp (powerRingMap f q) := by
  cases q with
  | zero => rfl
  | succ q =>
    exact congrArg (fun m => (m.left.app (op ⦋q⦌)).right.hom)
      (resolutionMap_comp f g)

end CommAlgCat.PolynomialGroundTransport

end
