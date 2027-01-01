/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleBaseChangeComparisons
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleCoefficientPoints
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleGeometricPointsCommonUniverse
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleInverseImageAdjunction
public import MathlibExt.CategoryTheory.Sites.Point.SkyscraperUnit
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.CategoryTheory.Category.Cat

/-!
# Geometric stalks and inverse image on small étale sites

The pullback universal property identifies the geometric fibers before any
comparison of sheaves. Reindexing the product functor then identifies
direct images of skyscraper sheaves. The inverse-image stalk comparison
is `sheafFiberComapIso` for `Point.comap`, followed by the point isomorphism
induced by the geometric fiber comparison.
All abelian coefficients retain the universe `max u w`.

## References

* The Stacks Project, Section 59.36, Tags 03PZ, 03Q0 and 03Q1.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.DerivedSections
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels (etaleBaseChange)

universe u uA vA

namespace AlgebraicGeometry.Scheme

attribute [local instance] smallEtaleBaseChange_isContinuous
attribute [local instance] smallEtaleBaseChange_preservesFiniteLimits

/-- For `f : X ⟶ Y`, a geometric point `s` of `X`, and an étale object
`V` over `Y`, the fiber of `X ×_Y V` at `s` is equivalent to the fiber
of `V` at `s ≫ f`. -/
def smallEtaleGeometricFiberEquiv {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) (V : Y.Etale) :
    (pointSmallEtale s).fiber.obj ((etaleBaseChange f).obj V) ≃
      (pointSmallEtale (s ≫ f)).fiber.obj V :=
  ((Over.mapPullbackAdj f).homEquiv (Over.mk s) ((Etale.forget Y).obj V)).symm

/-- The geometric fiber equivalence is natural in the étale morphism. -/
theorem smallEtaleGeometricFiberEquiv_naturality
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) {V W : Y.Etale} (g : V ⟶ W)
    (x : (pointSmallEtale s).fiber.obj ((etaleBaseChange f).obj V)) :
    smallEtaleGeometricFiberEquiv f s W
        ((pointSmallEtale s).fiber.map ((etaleBaseChange f).map g) x) =
      (pointSmallEtale (s ≫ f)).fiber.map g (smallEtaleGeometricFiberEquiv f s V x) := by
  exact (Over.mapPullbackAdj f).homEquiv_naturality_right_symm x ((Etale.forget Y).map g)

/-- The functors `etaleBaseChange f ⋙ (smallEtaleGeometricPointCommon s).fiber`
and `(smallEtaleGeometricPointCommon (s ≫ f)).fiber` are naturally isomorphic,
with lifted fibers in coefficient universe `max u w`. -/
def smallEtaleCoefficientFiberIso.{w} {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    etaleBaseChange f ⋙ (smallEtaleGeometricPointCommon.{u, w} s).fiber ≅
      (smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).fiber :=
  NatIso.ofComponents
    (fun V ↦ (Equiv.ulift.trans
      ((smallEtaleGeometricFiberEquiv f s V).trans Equiv.ulift.symm)).toIso)
    (fun {V W} g ↦ by
      ext x
      apply ULift.ext
      exact smallEtaleGeometricFiberEquiv_naturality f s g x.down)

/-- The lifted fiber comparison sends a lift of `x` to the lift
of its image under the over-category pullback hom-equivalence. -/
theorem smallEtaleCoefficientFiberIso_hom_app.{w} {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (V : Y.Etale) (x : (smallEtaleGeometricPointCommon.{u, w} s).fiber.obj
      ((etaleBaseChange f).obj V)) :
    (smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x =
      ULift.up (smallEtaleGeometricFiberEquiv f s V x.down) := rfl

/-- For a scheme morphism `f : X ⟶ Y` and a geometric point
`s : Spec (.of Ω) ⟶ X` over a separably closed field, the category of elements
of `etaleBaseChange f ⋙ (smallEtaleGeometricPointCommon s).fiber` is initially
small in the coefficient universe `max u w`. -/
instance comapCoefficientPoint_initiallySmall.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    InitiallySmall.{max u w}
      (etaleBaseChange f ⋙ (smallEtaleGeometricPointCommon.{u, w} s).fiber).Elements := by
  let E := Cat.equivOfIso
    ((Functor.elementsFunctor).mapIso (smallEtaleCoefficientFiberIso.{u, w} f s))
  exact @initiallySmall_of_initial_of_initiallySmall
    _ _ _ _
    (smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).initiallySmall
    E.inverse (initial_of_adjunction E.symm.toAdjunction)

/-- For a scheme morphism `f : X ⟶ Y` and a geometric point
`s : Spec (.of Ω) ⟶ X` over a separably closed field, this is the point of
`Y.smallEtaleTopology` whose fiber functor is
`etaleBaseChange f ⋙ (smallEtaleGeometricPointCommon s).fiber`, with values
in `Type (max u w)`. -/
def comapCoefficientPoint.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) : Y.smallEtaleTopology.Point.{max u w} :=
  (smallEtaleGeometricPointCommon.{u, w} s).comap (etaleBaseChange f)
    (CoverPreserving.of_isContinuous (F := etaleBaseChange f)
      (J := Y.smallEtaleTopology) (K := X.smallEtaleTopology))

/-- For a scheme morphism `f : X ⟶ Y` and a geometric point
`s : Spec (.of Ω) ⟶ X` over a separably closed field, the isomorphism of points
from `comapCoefficientPoint f s` to `smallEtaleGeometricPointCommon (s ≫ f)`
is induced by `smallEtaleCoefficientFiberIso f s`. Its forward point map uses
the inverse fiber comparison; its inverse uses the forward fiber comparison.
Both points have fibers in `Type (max u w)`. -/
def comapCoefficientPointIso.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    comapCoefficientPoint.{u, w} f s ≅ smallEtaleGeometricPointCommon.{u, w} (s ≫ f) where
  hom := ⟨(smallEtaleCoefficientFiberIso.{u, w} f s).inv⟩
  inv := ⟨(smallEtaleCoefficientFiberIso.{u, w} f s).hom⟩
  hom_inv_id := by
    apply GrothendieckTopology.Point.hom_ext
    exact (smallEtaleCoefficientFiberIso.{u, w} f s).hom_inv_id
  inv_hom_id := by
    apply GrothendieckTopology.Point.hom_ext
    exact (smallEtaleCoefficientFiberIso.{u, w} f s).inv_hom_id

/-- For a scheme morphism `f : X ⟶ Y` and a geometric point
`s : Spec (.of Ω) ⟶ X` over a separably closed field, the stalk comparison
from `comapCoefficientPoint f s` to `smallEtaleGeometricPointCommon (s ≫ f)`
is induced by `comapCoefficientPointIso f s`. Its forward transformation is
`(comapCoefficientPointIso f s).inv.sheafFiber`. Coefficients lie in
`AddCommGrpCat.{max u w}`. -/
def comapCoefficientSheafFiberIso.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    (comapCoefficientPoint.{u, w} f s).sheafFiber (A := AddCommGrpCat.{max u w}) ≅
      (smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).sheafFiber where
  hom := (comapCoefficientPointIso.{u, w} f s).inv.sheafFiber
  inv := (comapCoefficientPointIso.{u, w} f s).hom.sheafFiber
  hom_inv_id := by
    rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp,
      (comapCoefficientPointIso.{u, w} f s).hom_inv_id,
      GrothendieckTopology.Point.Hom.sheafFiber_id]
  inv_hom_id := by
    rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp,
      (comapCoefficientPointIso.{u, w} f s).inv_hom_id,
      GrothendieckTopology.Point.Hom.sheafFiber_id]

/-- For a scheme morphism `f : X ⟶ Y` and a geometric point
`s : Spec (.of Ω) ⟶ X` over a separably closed field, inverse image along `f`
followed by the common-universe stalk at `s` is compared with the stalk at
`comapCoefficientPoint f s` by the inverse of Mathlib's `sheafFiberComapIso`
for `smallEtaleGeometricPointCommon s` and `etaleBaseChange f`.
Coefficients lie in `AddCommGrpCat.{max u w}`. -/
def comapCoefficientStalkIso.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    DerivedSections.smallEtaleInverseImageAbelian.{u, w} f ⋙
        (smallEtaleGeometricPointCommon.{u, w} s).sheafFiber ≅
      (comapCoefficientPoint.{u, w} f s).sheafFiber (A := AddCommGrpCat.{max u w}) :=
  ((smallEtaleGeometricPointCommon.{u, w} s).sheafFiberComapIso (etaleBaseChange f)
    (CoverPreserving.of_isContinuous (F := etaleBaseChange f)
      (J := Y.smallEtaleTopology) (K := X.smallEtaleTopology))
    AddCommGrpCat.{max u w}).symm

/-- Direct image of a skyscraper sheaf at `s` is naturally isomorphic
to the skyscraper sheaf at the geometric point `s ≫ f`. -/
def smallEtaleSkyscraperDirectImageIso.{w} {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (A : Type uA) [Category.{vA} A] [HasProducts.{max u w} A]
    [HasColimitsOfSize.{max u w, max u w} A] :
    (smallEtaleGeometricPointCommon.{u, w} s).skyscraperSheafFunctor (A := A) ⋙
        (etaleBaseChange f).sheafPushforwardContinuous A
          Y.smallEtaleTopology X.smallEtaleTopology ≅
      (smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).skyscraperSheafFunctor (A := A) := by
  let productFunctor : Type (max u w)ᵒᵖ ⥤ A ⥤ A := (piConst (C := A)).flip
  let E := isoWhiskerRight
    (NatIso.op (smallEtaleCoefficientFiberIso.{u, w} f s)).symm productFunctor
  let FF := fullyFaithfulSheafToPresheaf Y.smallEtaleTopology A
  exact (FF.whiskeringRight A).preimageIso
    ((CategoryTheory.flipFunctor Y.Etaleᵒᵖ A A).mapIso E)

/-- The direct-image skyscraper comparison reindexes a product coordinate
by the geometric-fiber equivalence. -/
@[reassoc]
theorem smallEtaleSkyscraperDirectImageIso_hom_app_π.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (A : Type uA) [Category.{vA} A] [HasProducts.{max u w} A]
    [HasColimitsOfSize.{max u w, max u w} A] (M : A) (V : Y.Etale)
    (x : (smallEtaleGeometricPointCommon.{u, w} s).fiber.obj
      ((etaleBaseChange f).obj V)) :
    ((smallEtaleSkyscraperDirectImageIso.{u, uA, vA, w} f s A).hom.app M).hom.app (op V) ≫
        Pi.π (fun (_ : (smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).fiber.obj V) ↦ M)
          ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) =
      Pi.π (fun (_ : (smallEtaleGeometricPointCommon.{u, w} s).fiber.obj
        ((etaleBaseChange f).obj V)) ↦ M) x := by
  let productFunctor : Type (max u w)ᵒᵖ ⥤ A ⥤ A := (piConst (C := A)).flip
  let E := isoWhiskerRight
    (NatIso.op (smallEtaleCoefficientFiberIso.{u, w} f s)).symm productFunctor
  let FF := fullyFaithfulSheafToPresheaf Y.smallEtaleTopology A
  have h := (FF.whiskeringRight A).map_preimage
    (X := (smallEtaleGeometricPointCommon.{u, w} s).skyscraperSheafFunctor (A := A) ⋙
      (etaleBaseChange f).sheafPushforwardContinuous A
        Y.smallEtaleTopology X.smallEtaleTopology)
    (Y := (smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).skyscraperSheafFunctor (A := A))
    ((CategoryTheory.flipFunctor Y.Etaleᵒᵖ A A).mapIso E).hom
  have hV := NatTrans.congr_app (NatTrans.congr_app h M) (op V)
  change ((smallEtaleSkyscraperDirectImageIso.{u, uA, vA, w} f s A).hom.app M).hom.app (op V) =
    Pi.map' ((smallEtaleCoefficientFiberIso.{u, w} f s).inv.app V) (fun _ ↦ 𝟙 M) at hV
  have he : (smallEtaleCoefficientFiberIso.{u, w} f s).inv.app V
      ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) = x := by
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
      ConcreteCategory.congr_hom
        ((smallEtaleCoefficientFiberIso.{u, w} f s).hom_inv_id_app V) x
  have hπ := Pi.map'_comp_π
    (f := fun (_ : (smallEtaleGeometricPointCommon.{u, w} s).fiber.obj
      ((etaleBaseChange f).obj V)) ↦ M)
    (g := fun (_ : (smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).fiber.obj V) ↦ M)
    ((smallEtaleCoefficientFiberIso.{u, w} f s).inv.app V) (fun _ ↦ 𝟙 M)
    ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x)
  have hmap := congrArg
    (fun k ↦ k ≫ Pi.π
      (fun (_ : (smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).fiber.obj V) ↦ M)
      ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x)) hV
  have hindex := congrArg
    (fun z ↦ Pi.π (fun (_ : (smallEtaleGeometricPointCommon.{u, w} s).fiber.obj
      ((etaleBaseChange f).obj V)) ↦ M) z ≫ 𝟙 M) he
  exact hmap.trans (hπ.trans (hindex.trans (Category.comp_id _)))

/-- The inverse skyscraper comparison reads the corresponding coordinate
over the image geometric point. -/
@[reassoc]
theorem smallEtaleSkyscraperDirectImageIso_inv_app_π.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (A : Type uA) [Category.{vA} A] [HasProducts.{max u w} A]
    [HasColimitsOfSize.{max u w, max u w} A] (M : A) (V : Y.Etale)
    (x : (smallEtaleGeometricPointCommon.{u, w} s).fiber.obj
      ((etaleBaseChange f).obj V)) :
    ((smallEtaleSkyscraperDirectImageIso.{u, uA, vA, w} f s A).inv.app M).hom.app (op V) ≫
        Pi.π (fun (_ : (smallEtaleGeometricPointCommon.{u, w} s).fiber.obj
          ((etaleBaseChange f).obj V)) ↦ M) x =
      Pi.π (fun (_ : (smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).fiber.obj V) ↦ M)
        ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) := by
  let e := smallEtaleSkyscraperDirectImageIso.{u, uA, vA, w} f s A
  let i : ((smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).skyscraperPresheaf M).obj (op V) ⟶
      ((smallEtaleGeometricPointCommon.{u, w} s).skyscraperPresheaf M).obj
        (op ((etaleBaseChange f).obj V)) := (e.inv.app M).hom.app (op V)
  let j : ((smallEtaleGeometricPointCommon.{u, w} s).skyscraperPresheaf M).obj
      (op ((etaleBaseChange f).obj V)) ⟶
      ((smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).skyscraperPresheaf M).obj (op V) :=
    (e.hom.app M).hom.app (op V)
  let p : ((smallEtaleGeometricPointCommon.{u, w} s).skyscraperPresheaf M).obj
      (op ((etaleBaseChange f).obj V)) ⟶ M := Pi.π _ x
  let π : ((smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).skyscraperPresheaf M).obj (op V) ⟶ M :=
    Pi.π _ ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x)
  have hi : i ≫ j = 𝟙 _ := by
    have h := congrArg
      (fun a : (smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).skyscraperSheaf M ⟶
        (smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).skyscraperSheaf M ↦
          a.hom.app (op V)) (e.inv_hom_id_app M)
    exact h
  have h : j ≫ π = p :=
    smallEtaleSkyscraperDirectImageIso_hom_app_π.{u, uA, vA, w} f s A M V x
  change i ≫ p = π
  calc
    i ≫ p = i ≫ (j ≫ π) := congrArg (fun a ↦ i ≫ a) h.symm
    _ = (i ≫ j) ≫ π := (Category.assoc i j π).symm
    _ = π := by rw [hi]; exact Category.id_comp π

namespace DerivedSections

/-- The inverse-image/skyscraper map is the adjoint transpose
of the geometric reindexing of the direct-image skyscraper. -/
def smallEtaleSkyscraperInverseImageMap.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) (M : AddCommGrpCat.{max u w}) :
    (smallEtaleInverseImageAbelian.{u, w} f).obj
        ((smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).skyscraperSheaf M) ⟶
      (smallEtaleGeometricPointCommon.{u, w} s).skyscraperSheaf M :=
  ((smallEtaleInverseImageAbelianAdj.{u, w} f).homEquiv _ _).symm
    ((smallEtaleSkyscraperDirectImageIso.{u, (max u w) + 1, max u w, w}
      f s AddCommGrpCat.{max u w}).inv.app M)

/-- The inverse-image unit followed by direct image of
`smallEtaleSkyscraperInverseImageMap` equals the inverse of
`smallEtaleSkyscraperDirectImageIso`. -/
@[reassoc]
theorem smallEtaleSkyscraperInverseImageMap_unit_fac.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) (M : AddCommGrpCat.{max u w}) :
    (smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app
        ((smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).skyscraperSheaf M) ≫
        (smallEtaleDirectImage.{u, max u w} f).map
          (smallEtaleSkyscraperInverseImageMap.{u, w} f s M) =
      (smallEtaleSkyscraperDirectImageIso.{u, (max u w) + 1, max u w, w}
        f s AddCommGrpCat.{max u w}).inv.app M := by
  simpa only [smallEtaleSkyscraperInverseImageMap, Adjunction.homEquiv_apply] using
    ((smallEtaleInverseImageAbelianAdj.{u, w} f).homEquiv _ _).apply_symm_apply
      ((smallEtaleSkyscraperDirectImageIso.{u, (max u w) + 1, max u w, w}
        f s AddCommGrpCat.{max u w}).inv.app M)

/-- The adjoint skyscraper map commutes with coefficient morphisms. -/
@[reassoc]
theorem smallEtaleSkyscraperInverseImageMap_naturality.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    {M N : AddCommGrpCat.{max u w}} (g : M ⟶ N) :
    (smallEtaleInverseImageAbelian.{u, w} f).map
        ((smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).skyscraperSheafFunctor.map g) ≫
        smallEtaleSkyscraperInverseImageMap.{u, w} f s N =
      smallEtaleSkyscraperInverseImageMap.{u, w} f s M ≫
        (smallEtaleGeometricPointCommon.{u, w} s).skyscraperSheafFunctor.map g := by
  dsimp only [smallEtaleSkyscraperInverseImageMap]
  let q := smallEtaleSkyscraperDirectImageIso.{u, (max u w) + 1, max u w, w}
    f s AddCommGrpCat.{max u w}
  exact (smallEtaleInverseImageAbelianAdj.{u, w} f).homEquiv_naturality_right_square
    ((smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).skyscraperSheafFunctor.map g)
    (q.inv.app N) (q.inv.app M)
    ((smallEtaleGeometricPointCommon.{u, w} s).skyscraperSheafFunctor.map g)
    (q.inv.naturality g)

/-- Inverse image followed by the stalk at `s` is left adjoint to
the skyscraper functor at the image geometric point `s ≫ f`. -/
def smallEtaleInverseImageStalkAdj.{w} {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    smallEtaleInverseImageAbelian.{u, w} f ⋙
        (smallEtaleGeometricPointCommon.{u, w} s).sheafFiber
          (A := AddCommGrpCat.{max u w}) ⊣
      (smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).skyscraperSheafFunctor
        (A := AddCommGrpCat.{max u w}) :=
  ((smallEtaleInverseImageAbelianAdj.{u, w} f).comp
    ((smallEtaleGeometricPointCommon.{u, w} s).skyscraperSheafAdjunction
      (A := AddCommGrpCat.{max u w}))).ofNatIsoRight
    (smallEtaleSkyscraperDirectImageIso.{u, (max u w) + 1, max u w, w}
      f s AddCommGrpCat.{max u w})

/-- For a geometric point `s` of `X`, the stalk of `f⁻¹F` at `s`
is naturally isomorphic to the stalk of `F` at `s ≫ f`. -/
def smallEtaleInverseImageStalkIso.{w} {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    smallEtaleInverseImageAbelian.{u, w} f ⋙
        (smallEtaleGeometricPointCommon.{u, w} s).sheafFiber
          (A := AddCommGrpCat.{max u w}) ≅
      (smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).sheafFiber
        (A := AddCommGrpCat.{max u w}) :=
  comapCoefficientStalkIso.{u, w} f s ≪≫ comapCoefficientSheafFiberIso.{u, w} f s

private theorem comapCoefficientStalkIso_toPresheafFiber.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}) (V : Y.Etale)
    (x : (smallEtaleGeometricPointCommon.{u, w} s).fiber.obj
      ((etaleBaseChange f).obj V)) :
    ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app F).hom.app (op V) ≫
        (smallEtaleGeometricPointCommon.{u, w} s).toPresheafFiber
          ((etaleBaseChange f).obj V) x
          ((smallEtaleInverseImageAbelian.{u, w} f).obj F).obj ≫
        (comapCoefficientStalkIso.{u, w} f s).hom.app F =
      (comapCoefficientPoint.{u, w} f s).toPresheafFiber V x F.obj := by
  let L := smallEtaleInverseImageAbelian.{u, w} f
  let Φ := smallEtaleGeometricPointCommon.{u, w} s
  let Δ := comapCoefficientPoint.{u, w} f s
  let a := smallEtaleInverseImageAbelianAdj.{u, w} f
  let b := Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{max u w})
  let c := Δ.skyscraperSheafAdjunction (A := AddCommGrpCat.{max u w})
  let e := comapCoefficientStalkIso.{u, w} f s
  let q : Φ.skyscraperSheafFunctor ⋙ smallEtaleDirectImage.{u, max u w} f ≅
      Δ.skyscraperSheafFunctor :=
    Φ.skyscraperSheafFunctorCompSheafPushforwardContinuous (etaleBaseChange f)
      (CoverPreserving.of_isContinuous (F := etaleBaseChange f)
        (J := Y.smallEtaleTopology) (K := X.smallEtaleTopology)) AddCommGrpCat.{max u w}
  have hunit := CategoryTheory.unit_conjugateEquiv_symm c (a.comp b) q.inv F
  have hu : (a.comp b).unit.app F ≫
      (Φ.skyscraperSheafFunctor ⋙ smallEtaleDirectImage.{u, max u w} f).map
        (e.hom.app F) = c.unit.app F ≫ q.inv.app (Δ.sheafFiber.obj F) := by
    change c.unit.app F ≫ q.inv.app (Δ.sheafFiber.obj F) =
      (a.comp b).unit.app F ≫
        (Φ.skyscraperSheafFunctor ⋙ smallEtaleDirectImage.{u, max u w} f).map
          (e.hom.app F) at hunit
    exact hunit.symm
  have hh : a.unit.app F ≫ (smallEtaleDirectImage.{u, max u w} f).map
      (b.homEquiv (L.obj F) _ (e.hom.app F)) =
        c.unit.app F ≫ q.inv.app (Δ.sheafFiber.obj F) := by
    simpa only [Adjunction.comp_unit_app, Adjunction.homEquiv_apply,
      Functor.comp_map, CategoryTheory.Functor.map_comp, Category.assoc] using hu
  let V' := (etaleBaseChange f).obj V
  let M := Δ.sheafFiber.obj F
  let u : F.obj.obj (op V) ⟶ (L.obj F).obj.obj (op V') :=
    (a.unit.app F).hom.app (op V)
  let t : (L.obj F).obj.obj (op V') ⟶ (Φ.skyscraperPresheaf M).obj (op V') :=
    (b.homEquiv (L.obj F) M (e.hom.app F)).hom.app (op V')
  let π : (Φ.skyscraperPresheaf M).obj (op V') ⟶ M := Pi.π _ x
  have hp : (u ≫ t) ≫ π =
      ((c.unit.app F).hom.app (op V) ≫ (q.inv.app M).hom.app (op V)) ≫ π :=
    congrArg (fun k : F ⟶
      (Φ.skyscraperSheafFunctor ⋙ smallEtaleDirectImage.{u, max u w} f).obj M ↦
        k.hom.app (op V) ≫ π) hh
  have ht : t ≫ π = Φ.toPresheafFiber V' x (L.obj F).obj ≫ e.hom.app F :=
    Φ.skyscraperSheafAdjunction_homEquiv_app_π (e.hom.app F) V' x
  have hq : (q.inv.app M).hom.app (op V) ≫ π =
      Pi.π (fun (_ : Δ.fiber.obj V) ↦ M) x := by
    change (𝟙 _) ≫ π = π
    exact Category.id_comp π
  have hv : ((c.unit.app F).hom.app (op V) ≫ (q.inv.app M).hom.app (op V)) ≫ π =
      Δ.toPresheafFiber V x F.obj := by
    exact (Category.assoc ((c.unit.app F).hom.app (op V))
      ((q.inv.app M).hom.app (op V)) π).trans
        ((congrArg (fun k : (Δ.skyscraperPresheaf M).obj (op V) ⟶ M =>
          (c.unit.app F).hom.app (op V) ≫ k) hq).trans
            (Δ.skyscraperSheafAdjunction_unit_app_π F V x))
  change u ≫ (Φ.toPresheafFiber V' x (L.obj F).obj ≫ e.hom.app F) = _
  exact (congrArg (fun k => u ≫ k) ht.symm).trans
    ((Category.assoc u t π).symm.trans (hp.trans hv))

-- A morphism of points `γ : Φ₁ ⟶ Φ₂` sends the germ at `x` to the germ at the image of `x`.
private theorem toPresheafFiber_hom_presheafFiber_app
    {C : Type*} [Category* C] {J : GrothendieckTopology C} {A : Type*} [Category* A]
    [HasColimitsOfSize.{uA, uA} A] {Φ₁ Φ₂ : GrothendieckTopology.Point.{uA} J} (γ : Φ₁ ⟶ Φ₂)
    (P : Cᵒᵖ ⥤ A) (V : C) (x : Φ₂.fiber.obj V) :
    Φ₂.toPresheafFiber V x P ≫ γ.presheafFiber.app P =
      Φ₁.toPresheafFiber V (γ.hom.app V x) P := by
  rw [GrothendieckTopology.Point.Hom.presheafFiber_app]
  exact Φ₂.toPresheafFiber_presheafFiberDesc _ _ V x

private theorem comapCoefficientSheafFiberIso_toPresheafFiber.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}) (V : Y.Etale)
    (x : (comapCoefficientPoint.{u, w} f s).fiber.obj V) :
    (comapCoefficientPoint.{u, w} f s).toPresheafFiber V x F.obj ≫
        (comapCoefficientSheafFiberIso.{u, w} f s).hom.app F =
      (smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).toPresheafFiber V
        ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) F.obj := by
  exact toPresheafFiber_hom_presheafFiber_app
    (comapCoefficientPointIso.{u, w} f s).inv F.obj V x

/-- For an abelian sheaf `F` and a geometric fiber element `x` over `V`, the
inverse-image unit followed by the stalk comparison sends the germ of a
section at `x` to its germ at the corresponding point over the image of `s`. -/
@[reassoc]
theorem smallEtaleInverseImageStalkIso_toPresheafFiber.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}) (V : Y.Etale)
    (x : (smallEtaleGeometricPointCommon.{u, w} s).fiber.obj
      ((etaleBaseChange f).obj V)) :
    ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app F).hom.app (op V) ≫
        (smallEtaleGeometricPointCommon.{u, w} s).toPresheafFiber
          ((etaleBaseChange f).obj V) x
          ((smallEtaleInverseImageAbelian.{u, w} f).obj F).obj ≫
        (smallEtaleInverseImageStalkIso.{u, w} f s).hom.app F =
      (smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).toPresheafFiber V
        ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) F.obj := by
  let L := smallEtaleInverseImageAbelian.{u, w} f
  let Φ := smallEtaleGeometricPointCommon.{u, w} s
  let Δ := comapCoefficientPoint.{u, w} f s
  let Ψ := smallEtaleGeometricPointCommon.{u, w} (s ≫ f)
  let V' := (etaleBaseChange f).obj V
  let u : F.obj.obj (op V) ⟶ (L.obj F).obj.obj (op V') :=
    ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app F).hom.app (op V)
  let p : (L.obj F).obj.obj (op V') ⟶ Φ.sheafFiber.obj (L.obj F) :=
    Φ.toPresheafFiber V' x (L.obj F).obj
  let b : Φ.sheafFiber.obj (L.obj F) ⟶ Δ.sheafFiber.obj F :=
    (comapCoefficientStalkIso.{u, w} f s).hom.app F
  let c : Δ.sheafFiber.obj F ⟶ Ψ.sheafFiber.obj F :=
    (comapCoefficientSheafFiberIso.{u, w} f s).hom.app F
  let target : F.obj.obj (op V) ⟶ Ψ.sheafFiber.obj F :=
    Ψ.toPresheafFiber V ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) F.obj
  have h₁ : u ≫ (p ≫ b) = Δ.toPresheafFiber V x F.obj :=
    comapCoefficientStalkIso_toPresheafFiber.{u, w} f s F V x
  have h₂ : Δ.toPresheafFiber V x F.obj ≫ c = target :=
    comapCoefficientSheafFiberIso_toPresheafFiber.{u, w} f s F V x
  rw [smallEtaleInverseImageStalkIso, Iso.trans_hom, NatTrans.comp_app]
  change u ≫ (p ≫ (b ≫ c)) = target
  simpa only [Category.assoc] using
    (congrArg (fun k : F.obj.obj (op V) ⟶ Δ.sheafFiber.obj F => k ≫ c) h₁).trans h₂

private theorem smallEtaleInverseImageStalkIso_hom_eq_leftAdjointUniq.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    (smallEtaleInverseImageStalkIso.{u, w} f s).hom =
      (Adjunction.leftAdjointUniq (smallEtaleInverseImageStalkAdj.{u, w} f s)
        ((smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).skyscraperSheafAdjunction
          (A := AddCommGrpCat.{max u w}))).hom := by
  apply NatTrans.ext
  funext F
  let L := smallEtaleInverseImageAbelian.{u, w} f
  let Φ := smallEtaleGeometricPointCommon.{u, w} s
  let Ψ := smallEtaleGeometricPointCommon.{u, w} (s ≫ f)
  let a := smallEtaleInverseImageAbelianAdj.{u, w} f
  let b := Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{max u w})
  let c := Ψ.skyscraperSheafAdjunction (A := AddCommGrpCat.{max u w})
  let e := smallEtaleInverseImageStalkIso.{u, w} f s
  let q := smallEtaleSkyscraperDirectImageIso.{u, (max u w) + 1, max u w, w}
    f s AddCommGrpCat.{max u w}
  apply ((smallEtaleInverseImageStalkAdj.{u, w} f s).homEquiv F (Ψ.sheafFiber.obj F)).injective
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
  have htransport := Adjunction.homEquiv_ofNatIsoRight_apply (a.comp b) q
    (X := F) (Y := Ψ.sheafFiber.obj F) (e.hom.app F)
  have hcomp := congrFun
    (congrArg Equiv.toFun
      (congrFun (congrFun (Adjunction.comp_homEquiv a b) F) (Ψ.sheafFiber.obj F)))
    (e.hom.app F)
  have htranspose :
      (smallEtaleInverseImageStalkAdj.{u, w} f s).homEquiv F (Ψ.sheafFiber.obj F)
        (e.hom.app F) =
      a.homEquiv F _ (b.homEquiv (L.obj F) _ (e.hom.app F)) ≫
        q.hom.app (Ψ.sheafFiber.obj F) :=
    htransport.trans (congrArg (fun k => k ≫ q.hom.app (Ψ.sheafFiber.obj F)) hcomp)
  rw [htranspose]
  change (a.unit.app F ≫ (smallEtaleDirectImage.{u, max u w} f).map
    (b.homEquiv (L.obj F) _ (e.hom.app F))) ≫ q.hom.app (Ψ.sheafFiber.obj F) = c.unit.app F
  apply (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}).map_injective
  apply NatTrans.ext
  funext W
  apply Pi.hom_ext
  intro y
  let V := W.unop
  let x := (smallEtaleCoefficientFiberIso.{u, w} f s).inv.app V y
  have hy : (smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x = y := by
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
      ConcreteCategory.congr_hom ((smallEtaleCoefficientFiberIso.{u, w} f s).inv_hom_id_app V) y
  rw [← hy]
  let V' := (etaleBaseChange f).obj V
  let M := Ψ.sheafFiber.obj F
  let u : F.obj.obj (op V) ⟶ (L.obj F).obj.obj (op V') :=
    (a.unit.app F).hom.app (op V)
  let t : (L.obj F).obj.obj (op V') ⟶ (Φ.skyscraperPresheaf M).obj (op V') :=
    (b.homEquiv (L.obj F) M (e.hom.app F)).hom.app (op V')
  let r : (Φ.skyscraperPresheaf M).obj (op V') ⟶ (Ψ.skyscraperPresheaf M).obj (op V) :=
    (q.hom.app M).hom.app (op V)
  let p : (Φ.skyscraperPresheaf M).obj (op V') ⟶ M := Pi.π _ x
  let π : (Ψ.skyscraperPresheaf M).obj (op V) ⟶ M :=
    Pi.π _ ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x)
  have hr : r ≫ π = p :=
    smallEtaleSkyscraperDirectImageIso_hom_app_π.{u, (max u w) + 1, max u w, w}
      f s AddCommGrpCat.{max u w} M V x
  have ht : t ≫ p = Φ.toPresheafFiber V' x (L.obj F).obj ≫ e.hom.app F :=
    Φ.skyscraperSheafAdjunction_homEquiv_app_π (e.hom.app F) V' x
  have hv : (c.unit.app F).hom.app (op V) ≫ π =
      Ψ.toPresheafFiber V ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) F.obj :=
    Ψ.skyscraperSheafAdjunction_unit_app_π F V
      ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x)
  have hc : u ≫ Φ.toPresheafFiber V' x (L.obj F).obj ≫ e.hom.app F =
      Ψ.toPresheafFiber V
        ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) F.obj :=
    smallEtaleInverseImageStalkIso_toPresheafFiber.{u, w} f s F V x
  change ((u ≫ t) ≫ r) ≫ π = (c.unit.app F).hom.app (op V) ≫ π
  have hfirst : ((u ≫ t) ≫ r) ≫ π = u ≫ (t ≫ (r ≫ π)) := by
    simp only [Category.assoc]
  have hend : u ≫ (t ≫ p) = (c.unit.app F).hom.app (op V) ≫ π :=
    (congrArg (fun k : (L.obj F).obj.obj (op V') ⟶ M => u ≫ k) ht).trans
      (hc.trans hv.symm)
  exact hfirst.trans
    ((congrArg (fun k : (Φ.skyscraperPresheaf M).obj (op V') ⟶ M =>
      u ≫ (t ≫ k)) hr).trans hend)

/-- The stalk comparison is compatible with the units of the
inverse-image/stalk adjunction and the image-point stalk/skyscraper adjunction. -/
@[reassoc]
theorem smallEtaleInverseImageStalkIso_unit.{w} {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    (smallEtaleInverseImageStalkAdj.{u, w} f s).unit ≫
        whiskerRight (smallEtaleInverseImageStalkIso.{u, w} f s).hom
          ((smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).skyscraperSheafFunctor
            (A := AddCommGrpCat.{max u w})) =
      ((smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).skyscraperSheafAdjunction
        (A := AddCommGrpCat.{max u w})).unit := by
  rw [smallEtaleInverseImageStalkIso_hom_eq_leftAdjointUniq]
  exact Adjunction.unit_leftAdjointUniq_hom
    (smallEtaleInverseImageStalkAdj.{u, w} f s)
    ((smallEtaleGeometricPointCommon.{u, w} (s ≫ f)).skyscraperSheafAdjunction
      (A := AddCommGrpCat.{max u w}))

end DerivedSections

end AlgebraicGeometry.Scheme
