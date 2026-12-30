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

public import MathlibExt.Algebra.Category.CommAlgCat.Free
public import MathlibExt.Algebra.Category.CommAlgCat.RestrictScalars
public import MathlibExt.Algebra.Category.CommAlgCat.PolynomialRingArrow
public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Polynomial rings in an original algebra and a variable set

The original variable sets use native MvPolynomial.rename, with the
algebra maps restricted to original k. Native MvPolynomial.map gives
the coefficient-algebra maps; their original k-square earns k-linearity. Uncurrying
is exactly the existing simultaneous PolynomialRingArrow.polynomialMap.

The native algebraTensorAlgEquiv identifies P[X] with P tensor k[X].
Its actual pure-tensor formula and naturality in both coefficient maps
and variable maps supply the two-factor comparison used by variable-ground
polynomial rows. No contraction, exactness or comparison certificate is input.
Original k is retained. The coefficient carrier height max u v and the
variable height w are independent; the polynomial carrier height is max u v w.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace CommAlgCat

variable (k : Type u) [CommRing k]

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- The native polynomial construction, with original ground k and both inputs. -/
def polynomialBifunctor :
    CommAlgCat.{max u v} k ⥤ Type w ⥤ CommAlgCat.{max u v w} k where
  obj P :=
    { obj X := (restrictScalars (algebraMap k P)).obj
          (CommAlgCat.of P (MvPolynomial X P))
      map g := (restrictScalars (algebraMap k P)).map
          (CommAlgCat.ofHom (MvPolynomial.rename (R := P) g))
      map_id X := by
        apply CommAlgCat.hom_ext
        apply AlgHom.ext
        intro z
        change MvPolynomial.rename (R := P) (id : X → X) z = z
        rw [MvPolynomial.rename_id]
        rfl
      map_comp {X Y Z} f g := by
        apply CommAlgCat.hom_ext
        apply AlgHom.ext
        intro z
        change MvPolynomial.rename (R := P) (g ∘ f) z =
          MvPolynomial.rename g (MvPolynomial.rename f z)
        exact congrArg
          (fun h : MvPolynomial X P →ₐ[P] MvPolynomial Z P => h z)
          (MvPolynomial.rename_comp_rename f g).symm }
  map {P Q} f :=
    { app X := { hom' :=
          { toRingHom := MvPolynomial.map f.hom.toRingHom
            commutes' r := by
              change MvPolynomial.map f.hom.toRingHom
                  (MvPolynomial.C (algebraMap k P r)) =
                MvPolynomial.C (algebraMap k Q r)
              rw [MvPolynomial.map_C]
              exact congrArg MvPolynomial.C (f.hom.commutes r) } }
      naturality {X Y} g := by
        apply CommAlgCat.hom_ext
        apply AlgHom.ext
        intro z
        change MvPolynomial.map f.hom.toRingHom (MvPolynomial.rename g z) =
          MvPolynomial.rename g (MvPolynomial.map f.hom.toRingHom z)
        induction z using MvPolynomial.induction_on with
        | C p => simp
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p x hp => simp only [map_mul, MvPolynomial.rename_X,
            MvPolynomial.map_X, hp] }
  map_id P := by
    apply NatTrans.ext
    funext X
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro z
    change MvPolynomial.map (RingHom.id P) z = z
    exact MvPolynomial.map_id z
  map_comp f g := by
    apply NatTrans.ext
    funext X
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro z
    change MvPolynomial.map (g.hom.toRingHom.comp f.hom.toRingHom) z =
      MvPolynomial.map g.hom.toRingHom (MvPolynomial.map f.hom.toRingHom z)
    exact (MvPolynomial.map_map f.hom.toRingHom g.hom.toRingHom z).symm

/-- At the original common carrier height this is exactly the existing
free-over-P functor followed by its native scalar restriction. -/
def polynomialBifunctor_sameHeightIso (P : CommAlgCat.{max u v} k) :
    (polynomialBifunctor.{u, v, max u v} k).obj P ≅
      free.{max u v, 0} P ⋙ restrictScalars (algebraMap k P) :=
  NatIso.ofComponents
    (fun X =>
      { hom :=
          { hom' :=
              { toRingHom := RingHom.id (MvPolynomial X P)
                commutes' r := rfl } }
        inv :=
          { hom' :=
              { toRingHom := RingHom.id (MvPolynomial X P)
                commutes' r := rfl } }
        hom_inv_id := by
          apply CommAlgCat.hom_ext
          ext z
          rfl
        inv_hom_id := by
          apply CommAlgCat.hom_ext
          ext z
          rfl }) (by
    intro X Y g
    apply CommAlgCat.hom_ext
    ext z
    rfl)

/-- Both original maps are exactly the existing native coefficient/variable map. -/
theorem polynomialBifunctor_uncurry_map
    {P Q : CommAlgCat.{max u v} k} {X Y : Type w}
    (f : P ⟶ Q) (g : X → Y) :
    (((Functor.uncurry.obj (polynomialBifunctor.{u, v, w} k)).map
      (X := (P, X)) (Y := (Q, Y)) (f, (TypeCat.ofHom g : X ⟶ Y))).hom.toRingHom) =
        PolynomialRingArrow.polynomialMap f.hom.toRingHom g := by
  change (MvPolynomial.rename (R := Q) g).toRingHom.comp
      (MvPolynomial.map f.hom.toRingHom) =
    PolynomialRingArrow.polynomialMap f.hom.toRingHom g
  apply MvPolynomial.ringHom_ext
  · intro p
    change MvPolynomial.rename (R := Q) g (MvPolynomial.map f.hom.toRingHom (MvPolynomial.C p)) =
      PolynomialRingArrow.polynomialMap f.hom.toRingHom g (MvPolynomial.C p)
    rw [MvPolynomial.map_C, PolynomialRingArrow.polynomialMap_C]
    exact MvPolynomial.rename_C g _
  · intro x
    change MvPolynomial.rename (R := Q) g (MvPolynomial.map f.hom.toRingHom (MvPolynomial.X x)) =
      PolynomialRingArrow.polynomialMap f.hom.toRingHom g (MvPolynomial.X x)
    rw [MvPolynomial.map_X, PolynomialRingArrow.polynomialMap_X]
    exact MvPolynomial.rename_X g x

/-- The original simultaneous polynomial map on every actual polynomial. -/
theorem polynomialBifunctor_uncurry_apply
    {P Q : CommAlgCat.{max u v} k} {X Y : Type w}
    (f : P ⟶ Q) (g : X → Y) (z : MvPolynomial X P) :
    ((Functor.uncurry.obj (polynomialBifunctor.{u, v, w} k)).map
      (X := (P, X)) (Y := (Q, Y)) (f, (TypeCat.ofHom g : X ⟶ Y))).hom z =
        PolynomialRingArrow.polynomialMap f.hom.toRingHom g z :=
  RingHom.congr_fun (polynomialBifunctor_uncurry_map.{u, v, w} k f g) z

/-- Native polynomial base change, on the original module tensor carriers. -/
def polynomialTensorIso (P : CommAlgCat.{max u v} k) (X : Type w) :
    ModuleCat.tensorObjAt k (ModuleCat.of k P) (ModuleCat.of k (MvPolynomial X k)) ≅
      ModuleCat.of k (((polynomialBifunctor.{u, v, w} k).obj P).obj X) := by
  letI : Algebra k (MvPolynomial X P) :=
    restrictedAlgebra (algebraMap k P) (CommAlgCat.of P (MvPolynomial X P))
  letI : IsScalarTower k P (MvPolynomial X P) :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact (((MvPolynomial.algebraTensorAlgEquiv (σ := X) k P).restrictScalars k).toLinearEquiv).toModuleIso

/-- The native tensor representative keeps the original coefficient p and polynomial z. -/
theorem polynomialTensorIso_tmul
    (P : CommAlgCat.{max u v} k) (X : Type w) (p : P) (z : MvPolynomial X k) :
    (polynomialTensorIso.{u, v, w} k P X).hom.hom (p ⊗ₜ[k] z) =
      p • MvPolynomial.map (algebraMap k P) z :=
  MvPolynomial.algebraTensorAlgEquiv_tmul k P p z

/-- Coefficient transport commutes with the original ground map and original variable map. -/
theorem polynomialMap_map_ground
    {P Q : CommAlgCat.{max u v} k} {X Y : Type w}
    (f : P ⟶ Q) (g : X → Y) (z : MvPolynomial X k) :
    PolynomialRingArrow.polynomialMap f.hom.toRingHom g
        (MvPolynomial.map (algebraMap k P) z) =
      MvPolynomial.map (algebraMap k Q) (MvPolynomial.rename g z) := by
  induction z using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.map_C, PolynomialRingArrow.polynomialMap_C,
      MvPolynomial.rename_C]
    exact congrArg MvPolynomial.C (f.hom.commutes r)
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p x hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X,
      PolynomialRingArrow.polynomialMap_X, hp]

/-- The polynomial tensor comparison is natural in both original inputs. -/
@[reassoc]
theorem polynomialTensorIso_naturality
    {P Q : CommAlgCat.{max u v} k} {X Y : Type w}
    (f : P ⟶ Q) (g : X → Y) :
    ModuleCat.tensorHomAt k (ModuleCat.ofHom f.hom.toLinearMap)
        (ModuleCat.ofHom (MvPolynomial.rename (R := k) g).toLinearMap) ≫
          (polynomialTensorIso.{u, v, w} k Q Y).hom =
      (polynomialTensorIso.{u, v, w} k P X).hom ≫
        ModuleCat.ofHom (((Functor.uncurry.obj (polynomialBifunctor.{u, v, w} k)).map
          (X := (P, X)) (Y := (Q, Y)) (f, (TypeCat.ofHom g : X ⟶ Y))).hom.toLinearMap) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro p z
  change (polynomialTensorIso.{u, v, w} k Q Y).hom.hom
      (f.hom p ⊗ₜ[k] MvPolynomial.rename g z) =
    ((Functor.uncurry.obj (polynomialBifunctor.{u, v, w} k)).map
      (X := (P, X)) (Y := (Q, Y)) (f, (TypeCat.ofHom g : X ⟶ Y))).hom
        ((polynomialTensorIso.{u, v, w} k P X).hom.hom (p ⊗ₜ[k] z))
  have hu : ((Functor.uncurry.obj (polynomialBifunctor.{u, v, w} k)).map
      (X := (P, X)) (Y := (Q, Y)) (f, (TypeCat.ofHom g : X ⟶ Y))).hom
        ((polynomialTensorIso.{u, v, w} k P X).hom.hom (p ⊗ₜ[k] z)) =
    PolynomialRingArrow.polynomialMap f.hom.toRingHom g
      ((polynomialTensorIso.{u, v, w} k P X).hom.hom (p ⊗ₜ[k] z)) :=
    polynomialBifunctor_uncurry_apply.{u, v, w} k f g _
  rw [hu]
  rw [polynomialTensorIso_tmul.{u, v, w} k Q Y (f.hom p) (MvPolynomial.rename g z),
    polynomialTensorIso_tmul.{u, v, w} k P X p z]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
    PolynomialRingArrow.polynomialMap_C]
  change MvPolynomial.C (f.hom p) * MvPolynomial.map (algebraMap k Q) (MvPolynomial.rename g z) =
    MvPolynomial.C (f.hom p) * PolynomialRingArrow.polynomialMap f.hom.toRingHom g
      (MvPolynomial.map (algebraMap k P) z)
  exact congrArg (fun y : MvPolynomial Y Q => MvPolynomial.C (f.hom p) * y)
    (polynomialMap_map_ground.{u, v, w} k f g z).symm

end CommAlgCat

end
