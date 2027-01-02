/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.ComparisonCoordinates

/-!
# Naturality of comparison coordinates

The scalar extracted from a comparison arrow restricts along any test morphism by the usual
map on regular functions.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace ComparisonCoordinates
open CategoryTheory _root_.AlgebraicGeometry Opposite GeneralStackGeometry
open MathlibExt.AlgebraicGeometry.RootStacks MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries RootNaturality RootScalars
open FramedCoordinates
open RootCoordinatePullback FrameEquations RootArrows Pseudofunctor.LocallyDiscreteOpToCat
universe u
variable {X : Scheme.{u}} {L : X.Modules} {s : Section L} {n : ℕ} (R : RootStack L s n)
variable {U T W : Over X} (a : W ⟶ U) (p : W ⟶ T) (x : R.toRelativeStack.Fibre U)
    (y : R.toRelativeStack.Fibre T)
variable (e : structureModule U.left ≅ (rootObj R x).module) (f : structureModule T.left ≅
    (rootObj R y).module)

private lemma cancelIds {C : Type*} [Category C] {A B D : C} (h : A ⟶ B) (k : B ⟶ D) :
    𝟙 _ ≫ h ≫ 𝟙 _ ≫ k ≫ 𝟙 _ = h ≫ k := by simp

private lemma norm_desc (a : W ⟶ U) : normalized R a x =
    (RootObject.forget _ _ _).mapIso ((R.mapComparison a).app x) ≪≫
      (R.reindexing a).underlying.app (rootObj R x) := by
  apply Iso.ext
  exact cancelIds ((R.mapComparison a).hom.app x).iso.hom ((R.reindexing a).underlying.hom.app
    (rootObj R x))

private lemma coordinate_simplify {C : Type*} [Category C] {O V1 V2 V3 V4 V5 V6 V7 V8 : C}
    (i : O ≅ V1) (e : V1 ≅ V2) (l : V3 ≅ V2) (a : V4 ≅ V3) (g : V4 ⟶ V5)
    (b : V5 ≅ V6) (r : V6 ≅ V7) (f : V8 ≅ V7) (j : O ≅ V8) :
    (i ≪≫ e ≪≫ l.symm).hom ≫ (a.inv ≫ g ≫ b.hom) ≫ (j ≪≫ f ≪≫ r.symm).inv =
    (i ≪≫ e).hom ≫ ((a ≪≫ l).inv ≫ g ≫ (b ≪≫ r).hom) ≫ (j
      ≪≫ f).inv := by simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Category.assoc]

/-- The comparison unit is the scalar of the underlying module arrow in the two frames. -/
lemma raw_value (h : (pull R a).obj x ⟶ (pull R p).obj y) : ((raw R a p x y e f h).val).val =
    scalar W.left (End.of ((BaseFrames.pull a.left e).hom ≫ moduleHom R h ≫
      (BaseFrames.pull p.left f).inv)) := by
  change _ = scalar W.left (End.of (_ ≫ ((normalized R a x).inv ≫ (R.moduleForget W).map h ≫
    (normalized R p y).hom) ≫ _))
  erw [norm_desc R x a, norm_desc R y p]
  apply congrArg (fun k ↦ scalar W.left (End.of k))
  exact coordinate_simplify (basis a.left) ((BaseFrames.pb a.left).mapIso e)
    ((R.reindexing a).underlying.app _)
    ((RootObject.forget _ _ _).mapIso ((R.mapComparison a).app x)) ((R.moduleForget W).map h)
    ((RootObject.forget _ _ _).mapIso ((R.mapComparison p).app y))
      ((R.reindexing p).underlying.app _)
    ((BaseFrames.pb p.left).mapIso f) (basis p.left)

private lemma conjugate {C D : Type*} [Category C] [Category D] (P : C ⥤ D)
    {O A B : C} {V A' B' : D}
    (i : V ≅ P.obj O) (e : O ≅ A) (f : O ≅ B) (l : P.obj A ≅ A') (r : P.obj B ≅ B') (h : A ⟶ B) :
    ((i ≪≫ P.mapIso e) ≪≫ l).hom ≫ l.homCongr r (P.map h) ≫ ((i ≪≫ P.mapIso f) ≪≫ r).inv =
      i.hom ≫ P.map (e.hom ≫ h ≫ f.inv) ≫ i.inv := by simp [Functor.map_comp, Category.assoc]

/-- Restriction of the comparison unit is pullback of global units. -/
lemma raw_pull {V : Over X} (k : V ⟶ W) (a' : V ⟶ U) (p' : V ⟶ T) (ha : k ≫ a = a') (hp : k ≫ p
    = p')
    (h : (pull R a).obj x ⟶ (pull R p).obj y) :
    (raw R a' p' x y e f (pullHom h k a' p' ha hp)).val = Units.map k.left.appTop.hom.toMonoidHom
      (raw R a p x y e f h).val := by
  subst a' p'
  apply Units.ext
  change _ = k.left.appTop ((raw R a p x y e f h).val).val
  erw [raw_value R, raw_value R, moduleHom_pullHom R a p k x y h]
  erw [BaseFrames.pull_comp k.left a.left e, BaseFrames.pull_comp k.left p.left f]
  have H := conjugate (BaseFrames.pb k.left) (basis k.left) (BaseFrames.pull a.left e)
    (BaseFrames.pull p.left f)
    ((Scheme.Modules.pullbackComp k.left a.left).app (moduleObj R x))
      ((Scheme.Modules.pullbackComp k.left p.left).app (moduleObj R y)) (moduleHom R h)
  exact (congrArg (fun f ↦ scalar V.left (End.of f)) H).trans (scalar_pull k.left _)

end ComparisonCoordinates
end AlgebraicGeometry.RootStackArtin
