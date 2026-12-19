/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SplitTargetUnitExtImage

/-!
# Derived-category readouts of Ext returns

The Ext-to-shifted-Hom equivalence reads the additive return through the single-functor
comparisons of the exact return functor. A split target unit identifies coefficient-image
membership with equality to the coefficient readout of that return.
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

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. Assume derived categories for
$C,D$. For $r:GFY\to Y$ and $a\in\operatorname{Ext}^n_D(FX,FY)$, the shifted-Hom readout of
its return is $\mathrm{single}(\eta_X); c^{-1}_{G,FX}; G_*(a.\mathrm{hom}); c_{G,FY}[n];
\mathrm{single}(r)[n]$, where $c_G$ is the single-functor comparison of $G$. -/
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

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. Assume derived categories for
$C,D$, and let $r:GFY\to Y$ retract $\eta_Y$. A coefficient class $a$ is $F_*e$ for some
$e\in\operatorname{Ext}^n_C(X,Y)$ exactly when its shifted-Hom readout equals the
$F$-readout of its return. -/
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
