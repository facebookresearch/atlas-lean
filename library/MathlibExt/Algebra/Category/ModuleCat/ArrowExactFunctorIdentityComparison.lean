/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowExactFunctorComparisonUniqueness

/-!
# The identity coefficient functor and original comparison maps

The identity coefficient functor preserves the required native finite shapes.
Its original range comparison is fixed by the subtype characteristic, and the
literal quotient comparison is fixed by the native chart characteristic.
Neither identity result requires a supplied comparison map or model Iso.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u v
variable (R : Type u) [Ring R]

/-- **The native image-preserving identity functor has the original range identity map.**
For $R$ a ring and an actual arrow $f:M\to_R N$, the comparison for the identity
coefficient functor equals the range-functor image of the native identity arrow
Iso. Its original inclusion characteristic determines the map.

Fix a ring $R$, $F=\mathrm{Id}_{\mathsf{Mod}_R^v}$, and an original $f:M\to_R N$.
Set $A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$, with native chart $c_f:Q(f)\simeq A(f)$.
The identity arrow Iso is native Arrow.isoOfNatIso for the identity natural Iso of $F$.

Source: derived here.
-/
theorem actualArrowRangeExactFunctorIso_identity_hom
    (f : Arrow (ModuleCat.{v} R)) :
    ((actualArrowRangeExactFunctorIso (𝟭 (ModuleCat.{v} R))).app f).hom =
      (actualArrowRangeFunctor R).map
        (Arrow.isoOfNatIso (Iso.refl (𝟭 (ModuleCat.{v} R))) f).hom := by
  let a := Arrow.isoOfNatIso (Iso.refl (𝟭 (ModuleCat.{v} R))) f
  let i := (actualArrowRangeInclusion R).app f
  let i' := (actualArrowRangeInclusion R).app ((𝟭 (ModuleCat.{v} R)).mapArrow.obj f)
  have hm : (actualArrowRangeFunctor R).map a.hom ≫ i = i' :=
    (actualArrowRangeInclusion R).naturality a.hom
  have hu : (actualArrowRangeFunctor R).map a.hom ≫
      (𝟭 (ModuleCat.{v} R)).map i = i' := hm
  exact (actualArrowRangeExactFunctorIsoApp_hom_unique
    (𝟭 (ModuleCat.{v} R)) f ((actualArrowRangeFunctor R).map a.hom) hu).symm

/-- **The native identity coefficient functor has the original quotient identity map.**
For the same $R,f$, the quotient comparison for the identity functor equals
the quotient-functor image of the native identity arrow Iso. This follows from
native chart naturality and the range identity characteristic.

Fix a ring $R$, $F=\mathrm{Id}_{\mathsf{Mod}_R^v}$, and an original $f:M\to_R N$.
Set $A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$, with native chart $c_f:Q(f)\simeq A(f)$.
The identity arrow Iso is native Arrow.isoOfNatIso for the identity natural Iso of $F$.

Source: derived here.
-/
theorem actualArrowKernelQuotientExactFunctorIso_identity_hom
    (f : Arrow (ModuleCat.{v} R)) :
    ((actualArrowKernelQuotientExactFunctorIso (𝟭 (ModuleCat.{v} R))).app f).hom =
      (actualArrowKernelQuotientFunctor R).map
        (Arrow.isoOfNatIso (Iso.refl (𝟭 (ModuleCat.{v} R))) f).hom := by
  let a := Arrow.isoOfNatIso (Iso.refl (𝟭 (ModuleCat.{v} R))) f
  let c := ((actualArrowKernelQuotientRangeIso R).app f).hom
  let c' := ((actualArrowKernelQuotientRangeIso R).app
    ((𝟭 (ModuleCat.{v} R)).mapArrow.obj f)).hom
  have hm : (actualArrowKernelQuotientFunctor R).map a.hom ≫ c =
      c' ≫ (actualArrowRangeFunctor R).map a.hom :=
    (actualArrowKernelQuotientRangeIso R).hom.naturality a.hom
  have hu : (actualArrowKernelQuotientFunctor R).map a.hom ≫
      (𝟭 (ModuleCat.{v} R)).map c =
      c' ≫ ((actualArrowRangeExactFunctorIso (𝟭 (ModuleCat.{v} R))).app f).hom := by
    rw [actualArrowRangeExactFunctorIso_identity_hom]
    exact hm
  exact (actualArrowKernelQuotientExactFunctorIso_hom_unique
    (𝟭 (ModuleCat.{v} R)) f ((actualArrowKernelQuotientFunctor R).map a.hom) hu).symm

/-- **The inverse identity range comparison is the native inverse arrow-model map.**
For the same original arrow $f$, the inverse of the identity coefficient
comparison equals the inverse range-functor image of the native identity arrow Iso.

Fix a ring $R$, $F=\mathrm{Id}_{\mathsf{Mod}_R^v}$, and an original $f:M\to_R N$.
Set $A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$, with native chart $c_f:Q(f)\simeq A(f)$.
The identity arrow Iso is native Arrow.isoOfNatIso for the identity natural Iso of $F$.

Source: derived here.
-/
theorem actualArrowRangeExactFunctorIso_identity_inv
    (f : Arrow (ModuleCat.{v} R)) :
    ((actualArrowRangeExactFunctorIso (𝟭 (ModuleCat.{v} R))).app f).inv =
      ((actualArrowRangeFunctor R).mapIso
        (Arrow.isoOfNatIso (Iso.refl (𝟭 (ModuleCat.{v} R))) f)).inv := by
  have h := actualArrowRangeExactFunctorIso_identity_hom R f
  have he :
      (actualArrowRangeExactFunctorIso (𝟭 (ModuleCat.{v} R))).app f =
        (actualArrowRangeFunctor R).mapIso
          (Arrow.isoOfNatIso (Iso.refl (𝟭 (ModuleCat.{v} R))) f) := Iso.ext h
  exact congrArg (fun e => e.inv) he

/-- **The inverse identity quotient comparison is the native inverse arrow-model map.**
For the same $R,f$, the inverse quotient comparison equals the inverse of the
native quotient-functor image of the original identity arrow Iso.

Fix a ring $R$, $F=\mathrm{Id}_{\mathsf{Mod}_R^v}$, and an original $f:M\to_R N$.
Set $A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$, with native chart $c_f:Q(f)\simeq A(f)$.
The identity arrow Iso is native Arrow.isoOfNatIso for the identity natural Iso of $F$.

Source: derived here.
-/
theorem actualArrowKernelQuotientExactFunctorIso_identity_inv
    (f : Arrow (ModuleCat.{v} R)) :
    ((actualArrowKernelQuotientExactFunctorIso (𝟭 (ModuleCat.{v} R))).app f).inv =
      ((actualArrowKernelQuotientFunctor R).mapIso
        (Arrow.isoOfNatIso (Iso.refl (𝟭 (ModuleCat.{v} R))) f)).inv := by
  have h := actualArrowKernelQuotientExactFunctorIso_identity_hom R f
  have he :
      (actualArrowKernelQuotientExactFunctorIso (𝟭 (ModuleCat.{v} R))).app f =
        (actualArrowKernelQuotientFunctor R).mapIso
          (Arrow.isoOfNatIso (Iso.refl (𝟭 (ModuleCat.{v} R))) f) := Iso.ext h
  exact congrArg (fun e => e.inv) he

end ModuleCat
