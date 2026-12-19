/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.LinearAlgebra.QuotientKernelRangeSquare
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Literal kernel-quotient and range functors on module arrows

Let R be a ring and use the actual arrow category of ModuleCat R.
An object f is an actual module map M → N. Its two models are the
literal module M/ker f and the literal submodule range f.

An arrow square acts through its actual source map on the quotient
and its actual target map on the range. Native quotient and range
constructions give the maps; their already-derived identity and
composition laws give the functors. No coefficient map is assumed
invertible, injective or surjective.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace ModuleCat

universe u v

variable (R : Type u) [Ring R]

/-- **An actual module-arrow square has the original linear-map square equation.**
Let $R$ be a ring and let $f,g$ be arrows in $\operatorname{ModuleCat}_R^v$.
For an actual arrow morphism $\alpha:f\to g$, write $a=\alpha.left$ and
$b=\alpha.right$. Its native equation is $b\circ f=g\circ a$ on the original
module carriers, with the ring universe independent of the carrier universe.

Source: derived here.
-/
theorem actualModuleArrowSquare {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) :
    α.right.hom.comp f.hom.hom = g.hom.hom.comp α.left.hom := by
  exact congrArg (fun q : f.left ⟶ g.right => q.hom) (Arrow.w α).symm

/-- **The literal quotient by the original kernel is functorial on actual module arrows.**
For $f:M\to_R N$, the object is $M/\ker f$. For an actual square
$b\circ f=g\circ a$, its morphism sends $[x]\mapsto[a(x)]$.
Identity and composition are the native quotient-map laws derived from the
actual square, without a chosen replacement module.

Source: derived here.
-/
def actualArrowKernelQuotientFunctor :
    Arrow (ModuleCat.{v} R) ⥤ ModuleCat.{v} R where
  obj f := ModuleCat.of R (f.left ⧸ f.hom.hom.ker)
  map {f g} α := ModuleCat.ofHom
    (LinearMap.actualSquareQuotientMap f.hom.hom g.hom.hom
      α.left.hom α.right.hom (actualModuleArrowSquare R α))
  map_id f := by
    apply ModuleCat.hom_ext
    exact LinearMap.actualSquareQuotientMap_id f.hom.hom
  map_comp {f g h} α β := by
    apply ModuleCat.hom_ext
    exact (LinearMap.actualSquareQuotientMap_comp f.hom.hom g.hom.hom h.hom.hom
      α.left.hom α.right.hom β.left.hom β.right.hom
      (actualModuleArrowSquare R α) (actualModuleArrowSquare R β)).symm

/-- **The literal original range is functorial on actual module arrows.**
For $f:M\to_R N$, the object is the actual submodule $\operatorname{range}f$.
For $b\circ f=g\circ a$, the morphism sends an actual range element $y$ to
$b(y)$, using the native restriction of the actual target coefficient map.
Identity and composition require no ambient injectivity or surjectivity.

Source: derived here.
-/
def actualArrowRangeFunctor :
    Arrow (ModuleCat.{v} R) ⥤ ModuleCat.{v} R where
  obj f := ModuleCat.of R f.hom.hom.range
  map {f g} α := ModuleCat.ofHom
    (LinearMap.actualSquareRangeMap f.hom.hom g.hom.hom
      α.left.hom α.right.hom (actualModuleArrowSquare R α))
  map_id f := by
    apply ModuleCat.hom_ext
    exact LinearMap.actualSquareRangeMap_id f.hom.hom
  map_comp {f g h} α β := by
    apply ModuleCat.hom_ext
    exact (LinearMap.actualSquareRangeMap_comp f.hom.hom g.hom.hom h.hom.hom
      α.left.hom α.right.hom β.left.hom β.right.hom
      (actualModuleArrowSquare R α) (actualModuleArrowSquare R β)).symm

/-- **The quotient functor acts on the original source representative.**
For an actual square $\alpha:f\to g$ in $\operatorname{ModuleCat}_R^v$ and
$x$ in its original source module, the quotient-functor value is
$[x]\mapsto[\alpha.left(x)]$.

Source: derived here.
-/
@[simp]
theorem actualArrowKernelQuotientFunctor_map_mk
    {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) (x : f.left) :
    ((actualArrowKernelQuotientFunctor R).map α).hom (f.hom.hom.ker.mkQ x) =
      g.hom.hom.ker.mkQ (α.left.hom x) := rfl

/-- **The range functor acts by the original target coefficient map.**
For the same actual square and $y\in\operatorname{range}f$, the underlying
range-functor value is $\alpha.right(y)$ on the original target carrier.

Source: derived here.
-/
@[simp]
theorem actualArrowRangeFunctor_map_coe
    {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) (y : f.hom.hom.range) :
    (((actualArrowRangeFunctor R).map α).hom y : g.right) = α.right.hom y := rfl

end ModuleCat
