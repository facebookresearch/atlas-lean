/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowKernelQuotientRange

/-!
# Native first-isomorphism charts as an actual module-arrow natural Iso

The literal quotient and range functors are connected by the native first
isomorphism theorem for the original linear map. Its naturality is the
actual square law, with the source and target coefficient maps retained.

Actual arrow isomorphisms transport both models through native functor.mapIso.
Their forward and inverse maps act on the original representatives, rather
than selecting a new kernel quotient or range object.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace ModuleCat

universe u v

variable (R : Type u) [Ring R]

/-- **Native first-isomorphism charts form a natural Iso on actual module arrows.**
For a ring $R$ and $f:M\to_R N$ in $\operatorname{ModuleCat}_R^v$, the
component is the native chart $M/\ker f\simeq_R\operatorname{range}f$.
For an actual arrow square, the chart intertwines its original source map
on quotient classes and its original target map on range elements.

Source: derived here.
-/
def actualArrowKernelQuotientRangeIso :
    (actualArrowKernelQuotientFunctor R : Arrow (ModuleCat.{v} R) ⥤ ModuleCat.{v} R) ≅
      (actualArrowRangeFunctor R : Arrow (ModuleCat.{v} R) ⥤ ModuleCat.{v} R) :=
  NatIso.ofComponents (fun f => f.hom.hom.quotKerEquivRange.toModuleIso) (by
    intro f g α
    apply ModuleCat.hom_ext
    exact (LinearMap.actualSquare_quotKerEquivRange_naturality
      f.hom.hom g.hom.hom α.left.hom α.right.hom (actualModuleArrowSquare R α)).symm)

/-- **The native chart reads the original value f(x) from its original quotient class.**
For $f:M\to_R N$ and $x\in M$, the forward component sends $[x]$ to the
range element whose underlying value is the actual $f(x)$.

Source: derived here.
-/
@[simp]
theorem actualArrowKernelQuotientRangeIso_hom_mk_coe
    (f : Arrow (ModuleCat.{v} R)) (x : f.left) :
    (((actualArrowKernelQuotientRangeIso R).app f).hom.hom
      (f.hom.hom.ker.mkQ x) : f.right) = f.hom.hom x :=
  LinearMap.quotKerEquivRange_apply_mk f.hom.hom x

/-- **The inverse chart recovers the original quotient class of an actual image.**
For $f:M\to_R N$, $x\in M$ and any proof that $f(x)$ belongs to its actual
range, the inverse chart sends that image to $[x]\in M/\ker f$.

Source: derived here.
-/
@[simp]
theorem actualArrowKernelQuotientRangeIso_inv_image
    (f : Arrow (ModuleCat.{v} R)) (x : f.left) (hx : f.hom.hom x ∈ f.hom.hom.range) :
    ((actualArrowKernelQuotientRangeIso R).app f).inv.hom ⟨f.hom.hom x, hx⟩ =
      f.hom.hom.ker.mkQ x :=
  LinearMap.quotKerEquivRange_symm_apply_image f.hom.hom x hx

/-- **The forward natural chart has the actual quotient/range coefficient square.**
For $\alpha:f\to g$ in the actual module-arrow category, quotient transport
followed by the chart at $g$ equals the chart at $f$ followed by range transport.
Both coefficient maps are the actual components of $\alpha$.

Source: derived here.
-/
theorem actualArrowKernelQuotientRangeIso_naturality
    {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) :
    (actualArrowKernelQuotientFunctor R).map α ≫
        ((actualArrowKernelQuotientRangeIso R).app g).hom =
      ((actualArrowKernelQuotientRangeIso R).app f).hom ≫
        (actualArrowRangeFunctor R).map α :=
  (actualArrowKernelQuotientRangeIso R).hom.naturality α

/-- **The inverse natural chart has the actual range/quotient coefficient square.**
For the same actual square $\alpha:f\to g$, range transport followed by the
inverse chart equals the inverse chart followed by quotient transport.

Source: derived here.
-/
theorem actualArrowKernelQuotientRangeIso_inv_naturality
    {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) :
    (actualArrowRangeFunctor R).map α ≫
        ((actualArrowKernelQuotientRangeIso R).app g).inv =
      ((actualArrowKernelQuotientRangeIso R).app f).inv ≫
        (actualArrowKernelQuotientFunctor R).map α :=
  (actualArrowKernelQuotientRangeIso R).inv.naturality α

/-- **An actual arrow Iso transports quotient classes by its original source component.**
For an actual $e:f\simeq g$, native functor.mapIso supplies the quotient-model Iso.
Its forward map sends $[x]$ to $[e.hom.left(x)]$, with no chosen quotient-model input.

Source: derived here.
-/
@[simp]
theorem actualArrowKernelQuotient_mapIso_hom_mk
    {f g : Arrow (ModuleCat.{v} R)} (e : f ≅ g) (x : f.left) :
    ((actualArrowKernelQuotientFunctor R).mapIso e).hom.hom (f.hom.hom.ker.mkQ x) =
      g.hom.hom.ker.mkQ (e.hom.left.hom x) :=
  actualArrowKernelQuotientFunctor_map_mk R e.hom x

/-- **The inverse actual arrow Iso recovers quotient classes by its source component.**
For the same $e:f\simeq g$ and $y$ in the original source of $g$, the inverse
quotient-model map sends $[y]$ to $[e.inv.left(y)]$.

Source: derived here.
-/
@[simp]
theorem actualArrowKernelQuotient_mapIso_inv_mk
    {f g : Arrow (ModuleCat.{v} R)} (e : f ≅ g) (y : g.left) :
    ((actualArrowKernelQuotientFunctor R).mapIso e).inv.hom (g.hom.hom.ker.mkQ y) =
      f.hom.hom.ker.mkQ (e.inv.left.hom y) :=
  actualArrowKernelQuotientFunctor_map_mk R e.inv y

/-- **An actual arrow Iso transports range elements by its original target component.**
For $e:f\simeq g$ and $y\in\operatorname{range}f$, the native range-model
Iso has underlying forward value $e.hom.right(y)$.

Source: derived here.
-/
@[simp]
theorem actualArrowRange_mapIso_hom_coe
    {f g : Arrow (ModuleCat.{v} R)} (e : f ≅ g) (y : f.hom.hom.range) :
    (((actualArrowRangeFunctor R).mapIso e).hom.hom y : g.right) = e.hom.right.hom y :=
  actualArrowRangeFunctor_map_coe R e.hom y

/-- **The inverse actual arrow Iso recovers range elements by its target component.**
For the same $e:f\simeq g$ and $y\in\operatorname{range}g$, the underlying
inverse value is the actual $e.inv.right(y)$.

Source: derived here.
-/
@[simp]
theorem actualArrowRange_mapIso_inv_coe
    {f g : Arrow (ModuleCat.{v} R)} (e : f ≅ g) (y : g.hom.hom.range) :
    (((actualArrowRangeFunctor R).mapIso e).inv.hom y : f.right) = e.inv.right.hom y :=
  actualArrowRangeFunctor_map_coe R e.inv y

end ModuleCat
