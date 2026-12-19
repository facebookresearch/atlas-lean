/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtTransfer

/-!
# Native derived readout of an exact-return transfer with an arbitrary source functor

The native Ext-to-shifted-Hom readout maps the coefficient class only through
the exact return functor. The actual source unit and arbitrary returned-target
map give its outer morphisms. The left source functor does not need an exact
derived functor, and no injectivity of its images or model-isomorphism premise
is used.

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
  (F : C ⥤ D) (G : D ⥤ C) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : 𝟭 C ⟶ F ⋙ G)

/-- **The actual native source-unit transfer has a shifted-Hom formula
using only the exact return.**
Let $C,D$ be abelian with independent category, Ext and native derived worlds,
let $F:C\to D$ be arbitrary and let $G:D\to C$ be exact additive.
Fix actual $\eta:\mathrm{id}_C\to GF$, original $X,Y$, coefficient target $Z$,
actual $r:GZ\to Y$, $n\in\mathbb N$ and coefficient class
$a\in\operatorname{Ext}^n_D(FX,Z)$.
The native readout is
$\mathrm{single}(\eta_X);c^{-1}_{G,FX};G_*(a.\mathrm{hom});c_{G,Z}[n];
\mathrm{single}(r)[n]$, where $c_G$ is the actual native single-functor comparison.
Native exact-functor Ext mapping and degree-zero composition prove this formula.
The left functor is never used as an exact derived functor.

Source: derived here. -/
lemma unitSourceExtTransfer_hom {X Y : C} {Z : D} (r : G.obj Z ⟶ Y)
    (n : ℕ) (a : Ext.{wD} (F.obj X) Z n) :
    (unitSourceExtTransfer F G η r n a).hom =
      (DerivedCategory.singleFunctor C 0).map (η.app X) ≫
        (G.mapDerivedCategorySingleFunctor 0).inv.app (F.obj X) ≫
        a.hom.map G.mapDerivedCategory ≫
        ((G.mapDerivedCategorySingleFunctor 0).hom.app Z)⟦(n : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctor C 0).map r)⟦(n : ℤ)⟧' := by
  change ((((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
    (mk₀ r) (add_zero n)).hom = _
  simp only [comp_hom, mk₀_hom, mapExactFunctor_hom G,
    ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Category.assoc]

end CategoryTheory.Abelian.Ext
