/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowRangeRestrictionIdentityCoherence
public import MathlibExt.Algebra.Category.ModuleCat.ArrowQuotientScalarRestriction

/-!
# Identity scalar restriction and the literal kernel quotient

The range comparison already intertwines native identity restriction and
its native arrow Iso. Native first-isomorphism chart naturality transports
this equality to the literal quotient by the original kernel.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace ModuleCat

universe u v
variable (R : Type u) [Ring R]

/-- **The identity scalar-restriction quotient comparison has the original native identity leg.**
For a ring $R$ and an actual arrow $f:M\to_R N$, the quotient comparison
followed by native restrictScalarsId on $M/\ker f$ equals the quotient-functor
image of the native identity-restriction arrow Iso.
This is derived through the actual first-isomorphism charts.

Fix a ring $R$, an original $f:M\to_R N$ in $\mathsf{Mod}_R^v$, and
$A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$. Let $e$ be native identity scalar restriction
and $a=\operatorname{Arrow.isoOfNatIso}(e,f)$ its actual arrow isomorphism.

Source: derived here.
-/
theorem actualArrowKernelQuotientRestrictScalarsIso_identity
    (f : Arrow (ModuleCat.{v} R)) :
    ((actualArrowKernelQuotientRestrictScalarsIso (RingHom.id R)).app f).hom ≫
        ((restrictScalarsId R).app ((actualArrowKernelQuotientFunctor R).obj f)).hom =
      (actualArrowKernelQuotientFunctor R).map (actualArrowRestrictScalarsIdIso R f).hom := by
  let F : ModuleCat.{v} R ⥤ ModuleCat.{v} R := restrictScalars (RingHom.id R)
  let e := restrictScalarsId R
  let a := actualArrowRestrictScalarsIdIso R f
  let q := ((actualArrowKernelQuotientRestrictScalarsIso (RingHom.id R)).app f).hom
  let r := ((actualArrowRangeRestrictScalarsIso (RingHom.id R)).app f).hom
  let c := ((actualArrowKernelQuotientRangeIso R).app f).hom
  let c' := ((actualArrowKernelQuotientRangeIso R).app (F.mapArrow.obj f)).hom
  have he : (e.app ((actualArrowKernelQuotientFunctor R).obj f)).hom ≫ c =
      F.map c ≫ (e.app ((actualArrowRangeFunctor R).obj f)).hom :=
    (e.hom.naturality c).symm
  have hq : q ≫ F.map c = c' ≫ r :=
    actualArrowKernelQuotientRestrictScalarsIso_hom_chart (RingHom.id R) f
  have hr : r ≫ (e.app ((actualArrowRangeFunctor R).obj f)).hom =
      (actualArrowRangeFunctor R).map a.hom :=
    actualArrowRangeRestrictScalarsIso_identity R f
  have hc : (actualArrowKernelQuotientFunctor R).map a.hom ≫ c =
      c' ≫ (actualArrowRangeFunctor R).map a.hom :=
    (actualArrowKernelQuotientRangeIso R).hom.naturality a.hom
  apply (cancel_mono c).1
  change (q ≫ (e.app ((actualArrowKernelQuotientFunctor R).obj f)).hom) ≫ c =
    (actualArrowKernelQuotientFunctor R).map a.hom ≫ c
  calc
    (q ≫ (e.app ((actualArrowKernelQuotientFunctor R).obj f)).hom) ≫ c =
        q ≫ ((e.app ((actualArrowKernelQuotientFunctor R).obj f)).hom ≫ c) :=
      Category.assoc _ _ _
    _ = q ≫ (F.map c ≫ (e.app ((actualArrowRangeFunctor R).obj f)).hom) :=
      congrArg (fun t => q ≫ t) he
    _ = (q ≫ F.map c) ≫ (e.app ((actualArrowRangeFunctor R).obj f)).hom :=
      (Category.assoc _ _ _).symm
    _ = (c' ≫ r) ≫ (e.app ((actualArrowRangeFunctor R).obj f)).hom := by rw [hq]
    _ = c' ≫ (r ≫ (e.app ((actualArrowRangeFunctor R).obj f)).hom) :=
      Category.assoc _ _ _
    _ = c' ≫ (actualArrowRangeFunctor R).map a.hom := by rw [hr]
    _ = (actualArrowKernelQuotientFunctor R).map a.hom ≫ c := hc.symm

/-- **The inverse identity quotient comparison is fixed by the actual native maps.**
For the same $R,f$, the inverse quotient comparison equals native identity
restriction on the original quotient followed by the inverse quotient-functor
image of the native arrow Iso. No inverse-model data is assumed.

Fix a ring $R$, an original $f:M\to_R N$ in $\mathsf{Mod}_R^v$, and
$A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$. Let $e$ be native identity scalar restriction
and $a=\operatorname{Arrow.isoOfNatIso}(e,f)$ its actual arrow isomorphism.

Source: derived here.
-/
theorem actualArrowKernelQuotientRestrictScalarsIso_identity_inverse
    (f : Arrow (ModuleCat.{v} R)) :
    ((actualArrowKernelQuotientRestrictScalarsIso (RingHom.id R)).app f).inv =
      ((restrictScalarsId R).app ((actualArrowKernelQuotientFunctor R).obj f)).hom ≫
        ((actualArrowKernelQuotientFunctor R).mapIso (actualArrowRestrictScalarsIdIso R f)).inv :=
  by
    let e := (actualArrowKernelQuotientRestrictScalarsIso (RingHom.id R)).app f
    let a := (actualArrowKernelQuotientFunctor R).mapIso (actualArrowRestrictScalarsIdIso R f)
    let r := ((restrictScalarsId R).app ((actualArrowKernelQuotientFunctor R).obj f)).hom
    have h : e.hom ≫ r = a.hom := actualArrowKernelQuotientRestrictScalarsIso_identity R f
    apply (cancel_epi e.hom).1
    change e.hom ≫ e.inv = e.hom ≫ (r ≫ a.inv)
    rw [Iso.hom_inv_id, ← Category.assoc, h, Iso.hom_inv_id]

end ModuleCat
