/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleOriginalArrowMap
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Actual native integer-double functor on original arrows

Objects of the native Arrow category are original morphisms. Their
actual squares give native cochain maps between the original integer
doubles. The original-arrow map identity and composition laws make
this a functor, with independent object and morphism universes.
No expected complex-valued functor is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

/-- **Actual native integer-double functor on original arrow objects and squares.**
Local data: $C$ has zero morphisms and zero object, with independent universes.
A native original arrow $a$ means $a.hom:a.left\to a.right$; $\sigma:a\to b$ is an actual square.
The native double $\mathcal D(a)$ has those original objects in degrees $0,1$.

Fix category $C$ with zero morphisms and zero object, with independent universes.
The native arrow object $a$ has original map $a.hom:a.left\to a.right$.
Define $\mathcal D(a)=\operatorname{double}(a.hom)$ in degrees $0,1$.
A native square $\sigma:a\to b$ maps to the actual native double map with
original components $(\sigma.left,\sigma.right)$ and its earned input square.

Source: derived here.
-/
def originalArrowDoubleFunctor : Arrow C ⥤ CochainComplex C ℤ where
  obj a := double a.hom (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
  map σ := doubleOriginalArrowMap σ.left σ.right (Arrow.w σ).symm
  map_id a := by
    simp only [Arrow.id_left, Arrow.id_right]
    exact doubleOriginalArrowMap_id
  map_comp σ τ := by
    simp only [Arrow.comp_left, Arrow.comp_right]
    exact (doubleOriginalArrowMap_comp _ _ _ _ _ _).symm

/-- **The actual original-arrow double functor has its native original object model.**
Local data: $C$ has zero morphisms and zero object, with independent universes.
A native original arrow $a$ means $a.hom:a.left\to a.right$; $\sigma:a\to b$ is an actual square.
The native double $\mathcal D(a)$ has those original objects in degrees $0,1$.

Fix $C$ as above and an original $f:X_0\to X_1$. The actual functor value on
$\operatorname{Arrow.mk}(f)$ is the literal native integer double of $f$.

Source: derived here.
-/
theorem originalArrowDoubleFunctor_obj {X₀ X₁ : C} (f : X₀ ⟶ X₁) :
    (originalArrowDoubleFunctor C).obj (Arrow.mk f) =
      double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) := rfl

/-- **The actual original-arrow double functor retains the source-map component.**
Local data: $C$ has zero morphisms and zero object, with independent universes.
A native original arrow $a$ means $a.hom:a.left\to a.right$; $\sigma:a\to b$ is an actual square.
The native double $\mathcal D(a)$ has those original objects in degrees $0,1$.

Fix $C$ as above and a native square $\sigma:a\to b$.
Its degree-zero map is $e_0^a;\sigma.left;(e_0^b)^{-1}$ on the native original terms.

Source: derived here.
-/
theorem originalArrowDoubleFunctor_map_zero {a b : Arrow C} (σ : a ⟶ b) :
    ((originalArrowDoubleFunctor C).map σ).f 0 =
      (doubleXIso₀ a.hom (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).hom ≫ σ.left ≫
        (doubleXIso₀ b.hom (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).inv :=
  doubleOriginalArrowMap_zero _ _ _

/-- **The actual original-arrow double functor retains the target-map component.**
Local data: $C$ has zero morphisms and zero object, with independent universes.
A native original arrow $a$ means $a.hom:a.left\to a.right$; $\sigma:a\to b$ is an actual square.
The native double $\mathcal D(a)$ has those original objects in degrees $0,1$.

Fix $C$ as above and a native square $\sigma:a\to b$.
Its degree-one map is $e_1^a;\sigma.right;(e_1^b)^{-1}$ on the native original terms.

Source: derived here.
-/
theorem originalArrowDoubleFunctor_map_one {a b : Arrow C} (σ : a ⟶ b) :
    ((originalArrowDoubleFunctor C).map σ).f 1 =
      (doubleXIso₁ a.hom (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).hom ≫
        σ.right ≫
        (doubleXIso₁ b.hom (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).inv :=
  doubleOriginalArrowMap_one _ _ _

end HomologicalComplex
