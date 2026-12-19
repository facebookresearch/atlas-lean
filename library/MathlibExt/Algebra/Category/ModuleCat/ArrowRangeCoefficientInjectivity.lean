/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowExactFunctorRangeCoefficientTransformation

/-!
# Intrinsic injectivity on original ranges of coefficient squares

An actual coefficient transformation gives a native arrow square. Its range
map is injective exactly when the actual target component is injective on
the original source range. No ambient injectivity or invertibility is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace ModuleCat

universe u v
variable (R : Type u) [Ring R]

/-- **Injectivity of an actual range map is target injectivity on the original range.**
For an actual module-arrow square $\alpha:f\to g$, the range-functor map is
injective if and only if its original target component is injective on
$\operatorname{range}f$. This keeps actual range elements and imposes no
ambient injectivity of $\alpha.right$.

Fix a ring $R$, module arrows $f:M\to_R N$, $g:M'\to_R N'$, and a square
$\alpha=(a,b):f\to g$ with $b\circ f=g\circ a$. Its original range objects are
$A(f)=\operatorname{range}f$, $A(g)=\operatorname{range}g$, and its target component is $b$.

Source: derived here.
-/
theorem actualArrowRangeFunctor_map_injective_iff
    {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) :
    Function.Injective ((actualArrowRangeFunctor R).map α).hom ↔
      ∀ x y : f.hom.hom.range, α.right.hom x = α.right.hom y → x = y := by
  constructor
  · intro h x y hxy
    apply h
    apply Subtype.ext
    exact hxy
  · intro h x y hxy
    apply h
    exact congrArg (fun z : g.hom.hom.range => (z : g.right)) hxy

/-- **Original range noninjectivity is witnessed by actual distinct range elements.**
For the same actual square, distinct $x,y\in\operatorname{range}f$ with
equal target-component values give distinct source range elements killed
by the induced range map. No zero or expected comparison map is substituted.

Fix a ring $R$, module arrows $f:M\to_R N$, $g:M'\to_R N'$, and a square
$\alpha=(a,b):f\to g$ with $b\circ f=g\circ a$. Its original range objects are
$A(f)=\operatorname{range}f$, $A(g)=\operatorname{range}g$, and its target component is $b$.

Source: derived here.
-/
theorem actualArrowRangeFunctor_map_not_injective_of_witness
    {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g)
    (x y : f.hom.hom.range) (hxy : x ≠ y) (hvalue : α.right.hom x = α.right.hom y) :
    ¬ Function.Injective ((actualArrowRangeFunctor R).map α).hom := by
  intro h
  exact hxy ((actualArrowRangeFunctor_map_injective_iff R α).1 h x y hvalue)

end ModuleCat
