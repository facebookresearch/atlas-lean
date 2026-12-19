/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SplitTargetUnitExtReturn

/-!
# The image obstruction of an exact native Ext coefficient map

An actual split target unit gives an additive return of native coefficient
classes. Mapping that return forward gives an idempotent operator whose fixed
classes are exactly the original coefficient image. Subtracting the operator
from the identity gives an explicit obstruction and a unique image-plus-kernel
decomposition, with no new Ext isomorphism or preservation-outcome premise.

Source: derived here.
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

/-- **The actual native Ext return defines an additive coefficient-image operator.**
Let $C,D$ be abelian with independent category and Ext worlds, let
$F:C\to D$, $G:D\to C$ be exact additive, and let
$\eta:\mathrm{id}_C\to GF$ be an actual natural transformation.
For original $X,Y$, $n\in\mathbb N$ and actual $r:GFY\to Y$, the operator on
$\operatorname{Ext}^n_D(FX,FY)$ sends $a$ to $F_*([\eta_X];G_*a;[r])$.
It is the composition of the actual native coefficient map and the explicit
additive return. No assertion of idempotence is needed to define it.

Source: derived here. -/
def splitTargetUnitProjector {Y : C} (r : G.obj (F.obj Y) ⟶ Y) (X : C) (n : ℕ) :
    Ext.{wD} (F.obj X) (F.obj Y) n →+ Ext.{wD} (F.obj X) (F.obj Y) n :=
  (F.mapExtAddHom X Y n).comp (splitTargetUnitReturn F G η r X n)

/-- **The actual coefficient-image operator gives an additive native Ext obstruction.**
Let $C,D,F,G,\eta$ have the original exact additive hypotheses and fix
original $X,Y$, $n\in\mathbb N$ and actual $r:GFY\to Y$.
The obstruction of $a\in\operatorname{Ext}^n_D(FX,FY)$ is
$a-F_*([\eta_X];G_*a;[r])$. It is an additive map on the actual coefficient
group. The target retraction law will identify its zero classes with the
original coefficient image.

Source: derived here. -/
def splitTargetUnitObstruction {Y : C} (r : G.obj (F.obj Y) ⟶ Y)
    (X : C) (n : ℕ) :
    Ext.{wD} (F.obj X) (F.obj Y) n →+ Ext.{wD} (F.obj X) (F.obj Y) n :=
  AddMonoidHom.id _ - splitTargetUnitProjector F G η r X n

/-- **A split target unit makes the native coefficient-image operator idempotent.**
Let $C,D,F,G,\eta$ have the original exact additive hypotheses, and fix actual
$r:GFY\to Y$ with $\eta_Y;r=\mathrm{id}_Y$.
For every original $X$, $n\in\mathbb N$ and actual coefficient class $a$,
applying the coefficient-image operator twice equals applying it once.
The explicit return recovers the original class used by the first application.

Source: derived here. -/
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

/-- **The native image obstruction vanishes exactly on the original coefficient image.**
Let $C,D,F,G,\eta$ have the original exact additive hypotheses and fix actual
$r:GFY\to Y$ with $\eta_Y;r=\mathrm{id}_Y$.
For original $X$, $n\in\mathbb N$ and actual
$a\in\operatorname{Ext}^n_D(FX,FY)$, its obstruction is zero if and only if
$a=F_*e$ for an actual $e\in\operatorname{Ext}^n_C(X,Y)$.
When the obstruction vanishes, the explicit return supplies that class.

Source: derived here. -/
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

/-- **The explicit return kills every actual native coefficient-image obstruction.**
Let $C,D,F,G,\eta$ have the original exact additive hypotheses and fix actual
$r:GFY\to Y$ with $\eta_Y;r=\mathrm{id}_Y$.
For every original $X$, $n\in\mathbb N$ and actual coefficient class $a$,
returning the obstruction of $a$ gives zero in
$\operatorname{Ext}^n_C(X,Y)$. Additivity and the actual left-inverse equation
prove this kernel statement.

Source: derived here. -/
lemma splitTargetUnitReturn_obstruction {Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (hr : η.app Y ≫ r = 𝟙 Y)
    (X : C) (n : ℕ) (a : Ext.{wD} (F.obj X) (F.obj Y) n) :
    splitTargetUnitReturn F G η r X n (splitTargetUnitObstruction F G η r X n a) =
      0 := by
  change splitTargetUnitReturn F G η r X n
      (a - (splitTargetUnitReturn F G η r X n a).mapExactFunctor F) = 0
  rw [map_sub, splitTargetUnitReturn_mapExactFunctor F G η r hr, sub_self]

/-- **Every native coefficient class has its actual image-plus-return-kernel decomposition.**
Let $C,D,F,G,\eta$ have the original exact additive hypotheses and fix actual
$r:GFY\to Y$ with $\eta_Y;r=\mathrm{id}_Y$.
For original $X$, $n\in\mathbb N$ and actual coefficient class $a$, its native
coefficient image of the explicit return plus its obstruction equals $a$.
The obstruction belongs to the return kernel by the preceding native equation.
This is a decomposition of actual classes and introduces no group-isomorphism factory.

Source: derived here. -/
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
