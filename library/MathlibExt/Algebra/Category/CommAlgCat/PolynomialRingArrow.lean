/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.CategoryTheory.Comonad.BarResolution
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.ULift

/-!
# Actual polynomial free/forget over variable ground-ring arrows

An original ring arrow R→A is sent to R→R[A], with the original structural
coefficient map and actual formal variables. An original commuting square
(R→A)→(S→B) induces the genuine polynomial ring map changing coefficients
by R→S and variables by the original A→B function.

Free polynomials on (R,X) and the original ground/carrier pair of a ring arrow
form a genuine native adjunction. Its native comonad therefore gives the
actual augmented polynomial resolution functor on all original ring arrows,
with each commuting square's resolution map and all simplicial laws supplied
by the existing native comonad construction. No standard-resolution map or
coherence certificate is caller data.

The ring-arrow category uses one stable common carrier world. An explicit
ULift-square adapter accepts independent original ground/algebra universes.
The fixed-ground comparison with the existing CommAlgCat standard model and
the cotangent/derived ground-map transport are separate next obligations.

Sources, for the standard adjunction resolution: The Stacks Project, Chapter 92 (*The Cotangent
Complex*), Section 92.3 (Tag 08PN) and Sections 92.6 and 92.7; C. A. Weibel, *An Introduction to
Homological Algebra*, Cambridge Studies in Advanced Mathematics 38, Cambridge University Press,
1994, 8.6.16.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe w uR uS uA uB

namespace CommAlgCat.PolynomialRingArrow

/-- Native polynomial evaluation changes original coefficients and variables together. -/
def polynomialMap {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
    {X : Type uA} {Y : Type uB} (f : R →+* S) (g : X → Y) :
    MvPolynomial X R →+* MvPolynomial Y S :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp f) (fun x => MvPolynomial.X (g x))

/-- On a constant polynomial, `polynomialMap f g` applies `f` to the coefficient. -/
@[simp]
theorem polynomialMap_C {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
    {X : Type uA} {Y : Type uB} (f : R →+* S) (g : X → Y) (r : R) :
    polynomialMap f g (MvPolynomial.C r) = MvPolynomial.C (f r) :=
  MvPolynomial.eval₂Hom_C _ _ r

/-- `polynomialMap f g` sends the variable `X x` to the variable `X (g x)`. -/
@[simp]
theorem polynomialMap_X {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
    {X : Type uA} {Y : Type uB} (f : R →+* S) (g : X → Y) (x : X) :
    polynomialMap f g (MvPolynomial.X x) = MvPolynomial.X (g x) :=
  MvPolynomial.eval₂Hom_X' _ _ x

/-- The identity coefficient map and the identity variable map induce the identity of the
polynomial ring. -/
@[simp]
theorem polynomialMap_id (R : Type uR) [CommRing R] (X : Type uA) :
    polynomialMap (RingHom.id R) (id : X → X) = RingHom.id (MvPolynomial X R) := by
  ext <;> simp

/-- The polynomial map of composite coefficient and variable maps is the composite of the two
polynomial maps. -/
theorem polynomialMap_comp {R : Type uR} {S : Type uS} {T : Type*}
    [CommRing R] [CommRing S] [CommRing T]
    {X : Type uA} {Y : Type uB} {Z : Type*}
    (f : R →+* S) (h : S →+* T) (g : X → Y) (j : Y → Z) :
    polynomialMap (h.comp f) (j ∘ g) = (polynomialMap h j).comp (polynomialMap f g) := by
  ext <;> simp

/-- Actual free polynomial ring arrows on the displayed ground and variable pair. -/
def freeFunctor : (CommRingCat.{w} × Type w) ⥤ Arrow CommRingCat.{w} where
  obj P := Arrow.mk (CommRingCat.ofHom
    (MvPolynomial.C : P.1 →+* MvPolynomial P.2 P.1))
  map {P Q} f := Arrow.homMk f.1
    (CommRingCat.ofHom (polynomialMap f.1.hom (fun x => f.2 x))) (by
      apply CommRingCat.hom_ext
      ext r
      change MvPolynomial.C (f.1.hom r) = polynomialMap f.1.hom (fun x => f.2 x)
        (MvPolynomial.C r)
      rw [polynomialMap_C])
  map_id P := by
    apply Arrow.hom_ext
    · rfl
    · apply CommRingCat.hom_ext
      exact polynomialMap_id P.1 P.2
  map_comp f g := by
    apply Arrow.hom_ext
    · rfl
    · apply CommRingCat.hom_ext
      exact polynomialMap_comp f.1.hom g.1.hom (fun x => f.2 x) (fun x => g.2 x)

/-- Forget only the original ground and actual target carrier of a ring arrow. -/
def forgetFunctor : Arrow CommRingCat.{w} ⥤ (CommRingCat.{w} × Type w) where
  obj P := (P.left, (P.right : Type w))
  map f := (f.left, (forget CommRingCat.{w}).map f.right)
  map_id P := rfl
  map_comp f g := rfl

/-- Each original variable is inserted as its actual formal polynomial variable. -/
def unit : 𝟭 (CommRingCat.{w} × Type w) ⟶ freeFunctor ⋙ forgetFunctor where
  app P := (𝟙 P.1, TypeCat.ofHom (fun x : P.2 => (MvPolynomial.X x : MvPolynomial P.2 P.1)))
  naturality {P Q} f := by
    apply Prod.ext
    · change f.1 ≫ (𝟙 Q.1) = (𝟙 P.1) ≫ f.1
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · ext x
      change MvPolynomial.X (f.2 x) = polynomialMap f.1.hom (fun x => f.2 x)
        (MvPolynomial.X x)
      rw [polynomialMap_X]

/-- Original polynomial evaluation is the actual counit over its original ground. -/
def counit : forgetFunctor ⋙ freeFunctor ⟶ 𝟭 (Arrow CommRingCat.{w}) where
  app P := Arrow.homMk (𝟙 P.left)
    (CommRingCat.ofHom (MvPolynomial.eval₂Hom P.hom.hom (fun a : P.right => a))) (by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      exact (MvPolynomial.eval₂Hom_C P.hom.hom (fun a : P.right => a)
        (show P.left from r)).symm)
  naturality {P Q} f := by
    apply Arrow.hom_ext
    · change f.left ≫ (𝟙 Q.left) = (𝟙 P.left) ≫ f.left
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro r
        let r' : P.left := r
        change MvPolynomial.eval₂Hom Q.hom.hom (fun a : Q.right => a)
            (polynomialMap f.left.hom (fun a : P.right => f.right.hom a) (MvPolynomial.C r')) =
          f.right.hom (MvPolynomial.eval₂Hom P.hom.hom (fun a : P.right => a)
            (MvPolynomial.C r'))
        have hm := polynomialMap_C f.left.hom (fun a : P.right => f.right.hom a) r'
        have hL := (congrArg (MvPolynomial.eval₂Hom Q.hom.hom (fun a : Q.right => a)) hm).trans
          (MvPolynomial.eval₂Hom_C Q.hom.hom (fun a : Q.right => a) (f.left.hom r'))
        have hR := congrArg f.right.hom
          (MvPolynomial.eval₂Hom_C P.hom.hom (fun a : P.right => a) r')
        have hSq := congrArg (fun g : P.left ⟶ Q.right => g.hom r') f.w
        exact hL.trans (hSq.trans hR.symm)
      · intro a
        let a' : P.right := a
        change MvPolynomial.eval₂Hom Q.hom.hom (fun b : Q.right => b)
            (polynomialMap f.left.hom (fun b : P.right => f.right.hom b) (MvPolynomial.X a')) =
          f.right.hom (MvPolynomial.eval₂Hom P.hom.hom (fun b : P.right => b)
            (MvPolynomial.X a'))
        have hm := polynomialMap_X f.left.hom (fun b : P.right => f.right.hom b) a'
        have hL := (congrArg (MvPolynomial.eval₂Hom Q.hom.hom (fun b : Q.right => b)) hm).trans
          (MvPolynomial.eval₂Hom_X' Q.hom.hom (fun b : Q.right => b) (f.right.hom a'))
        have hR := congrArg f.right.hom
          (MvPolynomial.eval₂Hom_X' P.hom.hom (fun b : P.right => b) a')
        exact hL.trans hR.symm

/-- The genuine free polynomial/ground-carrier adjunction on original ring arrows. -/
def freeForgetAdjunction : freeFunctor ⊣ forgetFunctor where
  unit := unit
  counit := counit
  left_triangle_components P := by
    apply Arrow.hom_ext
    · change (𝟙 P.1) ≫ (𝟙 P.1) = 𝟙 P.1
      exact Category.id_comp _
    · apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro r
        change MvPolynomial.eval₂Hom
            (MvPolynomial.C : P.1 →+* MvPolynomial P.2 P.1) (fun a => a)
            (polynomialMap (RingHom.id P.1) (fun x : P.2 => MvPolynomial.X x)
              (MvPolynomial.C r)) = MvPolynomial.C r
        rw [polynomialMap_C, MvPolynomial.eval₂Hom_C]
        rfl
      · intro x
        change MvPolynomial.eval₂Hom
            (MvPolynomial.C : P.1 →+* MvPolynomial P.2 P.1) (fun a => a)
            (polynomialMap (RingHom.id P.1) (fun x : P.2 => MvPolynomial.X x)
              (MvPolynomial.X x)) = MvPolynomial.X x
        rw [polynomialMap_X, MvPolynomial.eval₂Hom_X']
  right_triangle_components P := by
    apply Prod.ext
    · change (𝟙 P.left) ≫ (𝟙 P.left) = 𝟙 P.left
      exact Category.id_comp _
    · ext a
      change MvPolynomial.eval₂Hom P.hom.hom (fun a : P.right => a)
        (MvPolynomial.X (show P.right from a)) = (show P.right from a)
      exact MvPolynomial.eval₂Hom_X' P.hom.hom (fun a : P.right => a) (show P.right from a)

/-- Variable-ground polynomial comonad, constructed from the actual native adjunction. -/
def polynomialComonad : Comonad (Arrow CommRingCat.{w}) := freeForgetAdjunction.toComonad

/-- Every original ring square has its actual canonical augmented polynomial resolution map. -/
def resolutionFunctor : Arrow CommRingCat.{w} ⥤
    SimplicialObject.Augmented (Arrow CommRingCat.{w}) :=
  Comonad.resolutionAugmentedFunctor polynomialComonad

/-- Project the actual arrow resolution to its original target rings. -/
def ringResolutionFunctor : Arrow CommRingCat.{w} ⥤
    SimplicialObject.Augmented CommRingCat.{w} :=
  resolutionFunctor ⋙
    (SimplicialObject.Augmented.whiskering (Arrow CommRingCat.{w}) CommRingCat.{w}).obj
      (Arrow.rightFunc : Arrow CommRingCat.{w} ⥤ CommRingCat.{w})

/-- The actual coefficient/variable formula of the original ring-square map at degree zero. -/
@[simp]
theorem ringResolutionMap_zero_X {P Q : Arrow CommRingCat.{w}} (f : P ⟶ Q) (a : P.right) :
    (((ringResolutionFunctor.map f).left.app (op ⦋0⦌)).hom
      (MvPolynomial.X a)) = MvPolynomial.X (f.right.hom a) := by
  change polynomialMap f.left.hom (fun a => f.right.hom a) (MvPolynomial.X a) = _
  rw [polynomialMap_X]
  rfl

/-- The map respects every original simplicial operator by native functoriality. -/
@[reassoc]
theorem ringResolutionMap_naturality {P Q : Arrow CommRingCat.{w}} (f : P ⟶ Q)
    {i j : SimplexCategoryᵒᵖ} (θ : i ⟶ j) :
    (ringResolutionFunctor.obj P).left.map θ ≫ (ringResolutionFunctor.map f).left.app j =
      (ringResolutionFunctor.map f).left.app i ≫ (ringResolutionFunctor.obj Q).left.map θ :=
  (ringResolutionFunctor.map f).left.naturality θ

/-- The actual original target map is retained by the augmented resolution map. -/
@[simp]
theorem ringResolutionMap_right {P Q : Arrow CommRingCat.{w}} (f : P ⟶ Q) :
    (ringResolutionFunctor.map f).right = f.right := rfl

/-- Independent original ground/algebra universes enter the stable common arrow world explicitly. -/
def liftedSquare {R : Type uR} {S : Type uS} {A : Type uA} {B : Type uB}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    (α : R →+* A) (β : S →+* B) (f : R →+* S) (g : A →+* B)
    (h : β.comp f = g.comp α) :
    Arrow.mk (CommRingCat.ofHom (α.ulift.{max uR uS uA uB, max uR uS uA uB})) ⟶
      Arrow.mk (CommRingCat.ofHom (β.ulift.{max uR uS uA uB, max uR uS uA uB})) :=
  Arrow.homMk
    (CommRingCat.ofHom (f.ulift.{max uR uS uA uB, max uR uS uA uB}))
    (CommRingCat.ofHom (g.ulift.{max uR uS uA uB, max uR uS uA uB})) (by
      apply CommRingCat.hom_ext
      ext x
      exact congrArg ULift.up (RingHom.congr_fun h x.down))

end CommAlgCat.PolynomialRingArrow

end
