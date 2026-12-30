/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Geometric points of étale base changes

A lift through a base-changed étale object is determined by its projection to the
original object. This identifies the two skyscraper sheaves by reindexing their products.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage

universe u

variable {X T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ T) (f : T ⟶ X)

open Scheme (pointSmallEtale)

/-- A geometric lift along a pulled chart projects to a lift along the original chart. -/
def projectLift (U : X.Etale) (a : (pointSmallEtale s).fiber.obj ((etaleBaseChange f).obj U)) :
    (pointSmallEtale (s ≫ f)).fiber.obj U :=
  Over.homMk (a.left ≫ projection f U) (by
    change _ ≫ U.hom = s ≫ f
    rw [Category.assoc, show projection f U ≫ U.hom =
      ((etaleBaseChange f).obj U).hom ≫ f from pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ f) (Over.w a))

/-- Lifting a geometric point to a chart commutes with scheme-theoretic base change. -/
def liftEquiv (U : X.Etale) :
    (pointSmallEtale (s ≫ f)).fiber.obj U ≃
      (pointSmallEtale s).fiber.obj ((etaleBaseChange f).obj U) where
  toFun a := Over.homMk (pullback.lift a.left s (Over.w a)) (pullback.lift_snd _ _ _)
  invFun := projectLift s f U
  left_inv a := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _
  right_inv a := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (Over.w a).symm

/-- Projecting a lift commutes with a chart map by
`SmallEtaleGeometry.projection_naturality`. -/
private theorem projectLift_map {U V : X.Etale} (i : V ⟶ U)
    (a : (pointSmallEtale s).fiber.obj ((etaleBaseChange f).obj V)) :
    projectLift s f U ((pointSmallEtale s).fiber.map ((etaleBaseChange f).map i) a) =
      (pointSmallEtale (s ≫ f)).fiber.map i (projectLift s f V a) := by
  apply Over.OverMorphism.ext
  change (a.left ≫ ((etaleBaseChange f).map i).left) ≫ projection f U =
    (a.left ≫ projection f V) ≫ i.left
  rw [Category.assoc, SmallEtaleGeometry.projection_naturality, Category.assoc]

/-- Sending a geometric lift through an étale chart morphism and then base changing the lift
gives the same lift as first base changing and then applying the base-changed morphism. -/
theorem liftEquiv_map {U V : X.Etale} (i : V ⟶ U)
    (a : (pointSmallEtale (s ≫ f)).fiber.obj V) :
    (pointSmallEtale s).fiber.map ((etaleBaseChange f).map i) (liftEquiv s f V a) =
      liftEquiv s f U ((pointSmallEtale (s ≫ f)).fiber.map i a) := by
  apply (liftEquiv s f U).symm.injective
  rw [Equiv.symm_apply_apply]
  exact (projectLift_map s f i _).trans
    (congrArg ((pointSmallEtale (s ≫ f)).fiber.map i) ((liftEquiv s f V).symm_apply_apply a))

/-- The equivalences of lifts are natural in the étale object. -/
def fiberIso : (pointSmallEtale (s ≫ f)).fiber ≅
    etaleBaseChange f ⋙ (pointSmallEtale s).fiber :=
  NatIso.ofComponents (fun U => (liftEquiv s f U).toIso) (by
    intro V U i
    apply ConcreteCategory.hom_ext
    intro a
    exact (liftEquiv_map s f i a).symm)

variable [HasInverseImage f]

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For a commutative monoid `M` and a geometric
point `s` of `T`, the direct image of the skyscraper sheaf with value `M` at `s` is isomorphic
to the skyscraper sheaf with value `M` at `s ≫ f`. -/
def skyscraperIso (M : CommMonCat.{u}) :
    ((etaleBaseChange f).sheafPushforwardContinuous CommMonCat.{u}
      X.smallEtaleTopology T.smallEtaleTopology).obj ((pointSmallEtale s).skyscraperSheaf M) ≅
      (pointSmallEtale (s ≫ f)).skyscraperSheaf M :=
  ObjectProperty.isoMk _ (Functor.isoWhiskerRight (NatIso.op (fiberIso s f)) (piConst.obj M))

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For a commutative monoid `M`, a geometric
point `s` and an étale lift of `s ≫ f`, the skyscraper comparison followed by projection at that
lift equals projection at the corresponding lift of `s` on the base-changed chart, by
`Pi.map'_comp_π`. -/
theorem skyscraperIso_π (M : CommMonCat.{u}) (U : X.Etale)
    (a : (pointSmallEtale (s ≫ f)).fiber.obj U) :
    (skyscraperIso s f M).hom.hom.app (op U) ≫
      Pi.π (fun _ : (pointSmallEtale (s ≫ f)).fiber.obj U => M) a =
    Pi.π (fun _ : (pointSmallEtale s).fiber.obj ((etaleBaseChange f).obj U) => M)
      (liftEquiv s f U a) := by
  exact (Pi.map'_comp_π (f := fun _ => M) (g := fun _ => M)
    (liftEquiv s f U) (fun _ => 𝟙 _) a).trans (Category.comp_id _)

end MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
