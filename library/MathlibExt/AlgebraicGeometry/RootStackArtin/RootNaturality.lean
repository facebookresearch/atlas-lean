/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStacks

/-!
# Naturality of the underlying module arrow

The composition normalization of the root pseudofunctor identifies transport of an arrow over
a composite with the usual pullback of its underlying module map.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace RootNaturality
open CategoryTheory Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.RootStacks MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open _root_.AlgebraicGeometry.GeneralStackGeometry
universe u

variable {X : Scheme.{u}} {L : X.Modules} {s : Section L} {n : ℕ} (R : RootStack L s n)

/-- Reindex a stack point along a morphism over the base. -/
abbrev pull {T Z : Over X} (f : Z ⟶ T) := (R.pseudofunctor.map f.op.toLoc).toFunctor
/-- The underlying module obtained from the prescribed root-fibre equivalence. -/
abbrev moduleObj {T : Over X} (x : R.toRelativeStack.Fibre T) := (R.moduleForget T).obj x
/-- The given comparison between the reindexed module and actual module pullback. -/
abbrev normalized {T Z : Over X} (a : Z ⟶ T) (x : R.toRelativeStack.Fibre T) :
    moduleObj R ((pull R a).obj x) ≅ (Scheme.Modules.pullback a.left).obj (moduleObj R x) :=
  (R.moduleComparison a).app x

/-- Transport a stack arrow to the map between the actual module pullbacks. -/
def moduleHom {T U Z : Over X} {a : Z ⟶ T} {b : Z ⟶ U}
    {x : R.toRelativeStack.Fibre T} {y : R.toRelativeStack.Fibre U}
    (h : (pull R a).obj x ⟶ (pull R b).obj y) :=
  ((normalized R a x).homCongr (normalized R b y)) ((R.moduleForget Z).map h)

/-- The component of the root pseudofunctor compositor. -/
abbrev compIso {T Z W : Over X} (a : Z ⟶ T) (k : W ⟶ Z) (x : R.toRelativeStack.Fibre T) :=
  (Cat.Hom.toNatIso (R.pseudofunctor.mapComp a.op.toLoc k.op.toLoc)).app x

private lemma normalized_comp {T Z W : Over X} (a : Z ⟶ T) (k : W ⟶ Z)
    (x : R.toRelativeStack.Fibre T) :
    normalized R (k ≫ a) x = (R.moduleForget W).mapIso (compIso R a k x) ≪≫
      normalized R k ((pull R a).obj x) ≪≫
      (Scheme.Modules.pullback k.left).mapIso (normalized R a x) ≪≫
      (Scheme.Modules.pullbackComp k.left a.left).app (moduleObj R x) :=
  Iso.ext (R.composition_normalization k a x)

private lemma pullHom_comp {T U Z W : Over X} (a : Z ⟶ T) (b : Z ⟶ U) (k : W ⟶ Z)
    (x : R.toRelativeStack.Fibre T) (y : R.toRelativeStack.Fibre U)
    (h : (pull R a).obj x ⟶ (pull R b).obj y) :
    pullHom h k (k ≫ a) (k ≫ b) =
      (compIso R a k x).hom ≫ (pull R k).map h ≫ (compIso R b k y).inv := by
  unfold pullHom
  erw [R.pseudofunctor.mapComp'_eq_mapComp a.op.toLoc k.op.toLoc,
    R.pseudofunctor.mapComp'_eq_mapComp b.op.toLoc k.op.toLoc]
  rfl

private lemma cancelTransport {D : Type*} [Category D] {A A' B B' : D}
    (i : A ≅ A') (j : B ≅ B') (v : A' ⟶ B') :
    i.homCongr j (i.hom ≫ v ≫ j.inv) = v := by simp

/-- Transporting an arrow of the stack to the underlying modules commutes with a further
pullback, after the two canonical pullback-composition isomorphisms. -/
lemma moduleHom_pullHom {T U Z W : Over X} (a : Z ⟶ T) (b : Z ⟶ U) (k : W ⟶ Z)
    (x : R.toRelativeStack.Fibre T) (y : R.toRelativeStack.Fibre U)
    (h : (pull R a).obj x ⟶ (pull R b).obj y) :
    moduleHom R (a := k ≫ a) (b := k ≫ b) (x := x) (y := y) (pullHom h k (k ≫ a) (k ≫ b)) =
      ((Scheme.Modules.pullbackComp k.left a.left).app (moduleObj R x)).homCongr
        ((Scheme.Modules.pullbackComp k.left b.left).app (moduleObj R y))
          ((Scheme.Modules.pullback k.left).map (moduleHom R h)) := by
  let G := R.moduleForget W
  let P := Scheme.Modules.pullback k.left
  let e := compIso R a k x
  let f := compIso R b k y
  have h₀ : (G.mapIso e).homCongr (G.mapIso f) (G.map (pullHom h k (k ≫ a) (k ≫ b))) =
      G.map ((pull R k).map h) := by
    rw [pullHom_comp R a b k x y, G.map_comp, G.map_comp]
    exact cancelTransport (G.mapIso e) (G.mapIso f) _
  have h₁ := NatIso.naturality_1 (R.moduleComparison k) h
  unfold moduleHom
  rw [normalized_comp R a k x, normalized_comp R b k y]
  erw [Iso.homCongr_trans, Equiv.trans_apply, Iso.homCongr_trans, Equiv.trans_apply,
    Iso.homCongr_trans, Equiv.trans_apply, h₀]
  have h₂ : (normalized R k ((pull R a).obj x)).homCongr (normalized R k ((pull R b).obj y))
      (G.map ((pull R k).map h)) = P.map ((R.moduleForget Z).map h) := h₁
  rw [h₂, ← P.map_homCongr]

end RootNaturality
end AlgebraicGeometry.RootStackArtin
