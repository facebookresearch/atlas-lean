/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SplitTargetUnitExtReturn

/-!
# Image obstructions of Ext coefficient maps

Mapping the additive return forward gives an idempotent endomorphism when the target unit
retracts. Its fixed classes are exactly the coefficient image. The difference from the
identity gives an obstruction and an image-plus-kernel decomposition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Abelian.Ext

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : 𝟭 C ⟶ F ⋙ G)

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. For $X,Y\in C$, $n\in\mathbb N$ and
$r:GFY\to Y$, define the additive endomorphism $a\mapsto F_*([\eta_X]; G_*a; [r])$ of
$\operatorname{Ext}^n_D(FX,FY)$. -/
def splitTargetUnitProjector {Y : C} (r : G.obj (F.obj Y) ⟶ Y) (X : C) (n : ℕ) :
    Ext.{wD} (F.obj X) (F.obj Y) n →+ Ext.{wD} (F.obj X) (F.obj Y) n :=
  (F.mapExtAddHom X Y n).comp (splitTargetUnitReturn F G η r X n)

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. For $X,Y\in C$, $n\in\mathbb N$ and
$r:GFY\to Y$, define the additive obstruction $a\mapsto a-F_*([\eta_X]; G_*a; [r])$. -/
def splitTargetUnitObstruction {Y : C} (r : G.obj (F.obj Y) ⟶ Y)
    (X : C) (n : ℕ) :
    Ext.{wD} (F.obj X) (F.obj Y) n →+ Ext.{wD} (F.obj X) (F.obj Y) n :=
  AddMonoidHom.id _ - splitTargetUnitProjector F G η r X n

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. If $r:GFY\to Y$ retracts $\eta_Y$, the
coefficient-image endomorphism is idempotent on $\operatorname{Ext}^n_D(FX,FY)$ for every
$X$ and $n$. -/
lemma splitTargetUnitProjector_idempotent {Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (hr : η.app Y ≫ r = 𝟙 Y)
    (X : C) (n : ℕ) (a : Ext.{wD} (F.obj X) (F.obj Y) n) :
    splitTargetUnitProjector F G η r X n
        (splitTargetUnitProjector F G η r X n a) =
      splitTargetUnitProjector F G η r X n a := by
  change (splitTargetUnitReturn F G η r X n
      ((splitTargetUnitReturn F G η r X n a).mapExactFunctor F)).mapExactFunctor F =
    (splitTargetUnitReturn F G η r X n a).mapExactFunctor F
  rw [splitTargetUnitReturn_mapExactFunctor F G η r hr]

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. If $r:GFY\to Y$ retracts $\eta_Y$, the
obstruction of $a\in\operatorname{Ext}^n_D(FX,FY)$ is zero exactly when $a=F_*e$ for some
$e\in\operatorname{Ext}^n_C(X,Y)$. -/
lemma splitTargetUnitObstruction_eq_zero_iff {Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (hr : η.app Y ≫ r = 𝟙 Y)
    (X : C) (n : ℕ) (a : Ext.{wD} (F.obj X) (F.obj Y) n) :
    splitTargetUnitObstruction F G η r X n a = 0 ↔
      ∃ e : Ext.{wC} X Y n, e.mapExactFunctor F = a := by
  change a - (splitTargetUnitReturn F G η r X n a).mapExactFunctor F = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro ha
    exact ⟨splitTargetUnitReturn F G η r X n a, ha.symm⟩
  · rintro ⟨e, rfl⟩
    rw [splitTargetUnitReturn_mapExactFunctor F G η r hr]

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. If $r:GFY\to Y$ retracts $\eta_Y$,
return of the image obstruction of every $a\in\operatorname{Ext}^n_D(FX,FY)$ is zero. -/
lemma splitTargetUnitReturn_obstruction {Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (hr : η.app Y ≫ r = 𝟙 Y)
    (X : C) (n : ℕ) (a : Ext.{wD} (F.obj X) (F.obj Y) n) :
    splitTargetUnitReturn F G η r X n (splitTargetUnitObstruction F G η r X n a) =
      0 := by
  change splitTargetUnitReturn F G η r X n
      (a - (splitTargetUnitReturn F G η r X n a).mapExactFunctor F) = 0
  rw [map_sub, splitTargetUnitReturn_mapExactFunctor F G η r hr, sub_self]

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. If $r:GFY\to Y$ retracts $\eta_Y$,
every coefficient class is the sum of the coefficient image of its return and its
obstruction;  the obstruction lies in the return kernel. -/
lemma splitTargetUnitImage_decomposition {Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (hr : η.app Y ≫ r = 𝟙 Y)
    (X : C) (n : ℕ) (a : Ext.{wD} (F.obj X) (F.obj Y) n) :
    (splitTargetUnitReturn F G η r X n a).mapExactFunctor F +
        splitTargetUnitObstruction F G η r X n a = a ∧
      splitTargetUnitReturn F G η r X n
        (splitTargetUnitObstruction F G η r X n a) = 0 := by
  constructor
  · change (splitTargetUnitReturn F G η r X n a).mapExactFunctor F +
        (a - (splitTargetUnitReturn F G η r X n a).mapExactFunctor F) = a
    rw [add_comm, sub_add_cancel]
  · exact splitTargetUnitReturn_obstruction F G η r hr X n a

end CategoryTheory.Abelian.Ext
