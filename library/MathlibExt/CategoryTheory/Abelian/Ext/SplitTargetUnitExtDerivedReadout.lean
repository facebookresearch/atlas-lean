/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SplitTargetUnitExtImage

/-!
# Native derived-category readouts of actual Ext coefficient returns

The native Ext-to-shifted-Hom equivalence reads the explicit return through
the actual single-functor comparisons of the exact return functor. The source
unit and original target map give its outer morphisms. With an actual split
target unit, this native readout also tests membership in the original
coefficient image. The morphism equality is derived as a criterion rather than
assumed as a comparison hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Abelian.Ext

universe uC vC uD vD wC wD tC tD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  [HasDerivedCategory.{tC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  [HasDerivedCategory.{tD} D]
  (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : 𝟭 C ⟶ F ⋙ G)

/-- **The actual native Ext return has its canonical shifted-Hom readout.**
Let $C,D$ be abelian with independent category, Ext and native derived-category
worlds, let $F,G$ be exact additive and let
$\eta:\mathrm{id}_C\to GF$ be an actual natural map.
For original $X,Y$, actual $r:GFY\to Y$, $n\in\mathbb N$ and coefficient class
$a\in\operatorname{Ext}^n_D(FX,FY)$, the native readout of its return is
$\mathrm{single}(\eta_X);c^{-1}_{G,FX};G_*(a.\mathrm{hom});
 c_{G,FY}[n];\mathrm{single}(r)[n]$.
Here $c_G$ is the actual native single-functor comparison of the exact $G$.
Native Ext mapping and both degree-zero composition readouts prove the formula.
No model isomorphism or expected comparison square is supplied.

Source: derived here. -/
lemma splitTargetUnitReturn_hom {X Y : C} (r : G.obj (F.obj Y) ⟶ Y)
    (n : ℕ) (a : Ext.{wD} (F.obj X) (F.obj Y) n) :
    (splitTargetUnitReturn F G η r X n a).hom =
      (DerivedCategory.singleFunctor C 0).map (η.app X) ≫
        (G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj X) ≫
        a.hom.map G.mapDerivedCategory ≫
        ((G.mapDerivedCategorySingleFunctor 0).hom.app (F.obj Y))⟦(n : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctor C 0).map r)⟦(n : ℤ)⟧' := by
  change ((((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
      (mk₀ r) (add_zero n)).hom = _
  simp only [comp_hom, mk₀_hom, mapExactFunctor_hom G,
    ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Category.assoc]

/-- **A split-target native derived readout exactly characterizes the original Ext image.**
Let $C,D,F,G,\eta$ have the original exact additive and independent-world
hypotheses. Fix actual $r:GFY\to Y$ with
$\eta_Y;r=\mathrm{id}_Y$, original $X$, $n\in\mathbb N$ and actual coefficient
class $a\in\operatorname{Ext}^n_D(FX,FY)$.
Then $a$ is an actual original coefficient image exactly when its native
shifted-Hom readout equals the native $F$-readout of its explicit return.
The actual image obstruction and injectivity of the native Ext-to-shifted-Hom
equivalence earn this criterion; the displayed readout equality is its conclusion.

Source: derived here. -/
lemma exists_coefficient_image_iff_splitTargetUnitReturn_hom {X Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (hr : η.app Y ≫ r = 𝟙 Y)
    (n : ℕ) (a : Ext.{wD} (F.obj X) (F.obj Y) n) :
    (∃ e : Ext.{wC} X Y n, e.mapExactFunctor F = a) ↔
      a.hom = (F.mapDerivedCategorySingleFunctor 0).inv.app X ≫
        (splitTargetUnitReturn F G η r X n a).hom.map F.mapDerivedCategory ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app Y)⟦(n : ℤ)⟧' := by
  rw [← splitTargetUnitObstruction_eq_zero_iff F G η r hr X n a,
    ← mapExactFunctor_hom F (splitTargetUnitReturn F G η r X n a)]
  constructor
  · intro h
    change a - (splitTargetUnitReturn F G η r X n a).mapExactFunctor F = 0 at h
    exact congrArg (fun e : Ext.{wD} (F.obj X) (F.obj Y) n => e.hom) (sub_eq_zero.mp h)
  · intro h
    have he : a = (splitTargetUnitReturn F G η r X n a).mapExactFunctor F :=
      (homEquiv (C := D)).injective h
    change a - (splitTargetUnitReturn F G η r X n a).mapExactFunctor F = 0
    exact sub_eq_zero.mpr he

end CategoryTheory.Abelian.Ext
