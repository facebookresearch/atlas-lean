/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowRangeScalarRestriction

/-!
# Identity scalar restriction and the actual original range chart

Native restriction by the identity ring homomorphism has its own natural Iso
to the identity functor. Native Arrow.isoOfNatIso gives the corresponding
actual arrow Iso. The earned range comparison intertwines these two native
identity maps; cancellation uses the original monic range inclusion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace ModuleCat

universe u v
variable (R : Type u) [Ring R]

/-- **The identity-restriction arrow Iso is the native Iso of the original natural Iso.**
For a ring $R$ and actual arrow $f:M\to_R N$, use native
$\operatorname{restrictScalarsId}R$ and native Arrow.isoOfNatIso.
This gives the actual restricted arrow to $f$, without a supplied model comparison.

Fix a ring $R$, an original $f:M\to_R N$ in $\mathsf{Mod}_R^v$, and
$A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$. Let $e$ be native identity scalar restriction
and $a=\operatorname{Arrow.isoOfNatIso}(e,f)$ its actual arrow isomorphism.

Source: derived here.
-/
def actualArrowRestrictScalarsIdIso (f : Arrow (ModuleCat.{v} R)) :
    (restrictScalars (RingHom.id R)).mapArrow.obj f ≅ f :=
  Arrow.isoOfNatIso (restrictScalarsId R) f

/-- **The identity scalar-restriction range comparison has its actual original identity leg.**
For the same $R,f$, the earned range comparison followed by the native
identity restriction Iso on $\operatorname{range}f$ equals the actual
range-functor image of the native arrow Iso. This follows from original
subtype characteristics, not a desired identity square.

Fix a ring $R$, an original $f:M\to_R N$ in $\mathsf{Mod}_R^v$, and
$A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$. Let $e$ be native identity scalar restriction
and $a=\operatorname{Arrow.isoOfNatIso}(e,f)$ its actual arrow isomorphism.

Source: derived here.
-/
theorem actualArrowRangeRestrictScalarsIso_identity (f : Arrow (ModuleCat.{v} R)) :
    ((actualArrowRangeRestrictScalarsIso (RingHom.id R)).app f).hom ≫
        ((restrictScalarsId R).app ((actualArrowRangeFunctor R).obj f)).hom =
      (actualArrowRangeFunctor R).map (actualArrowRestrictScalarsIdIso R f).hom := by
  let F : ModuleCat.{v} R ⥤ ModuleCat.{v} R := restrictScalars (RingHom.id R)
  let ι := (actualArrowRangeInclusion R).app f
  let ι' := (actualArrowRangeInclusion R).app (F.mapArrow.obj f)
  let e := (restrictScalarsId R)
  let a := actualArrowRestrictScalarsIdIso R f
  let c := ((actualArrowRangeRestrictScalarsIso (RingHom.id R)).app f).hom
  have he : F.map ι ≫ (e.app f.right).hom =
      (e.app ((actualArrowRangeFunctor R).obj f)).hom ≫ ι :=
    e.hom.naturality ι
  have hc : c ≫ F.map ι = ι' :=
    actualArrowRangeRestrictScalarsIsoApp_hom_inclusion (RingHom.id R) f
  have ha : (actualArrowRangeFunctor R).map a.hom ≫ ι =
      ι' ≫ (e.app f.right).hom :=
    (actualArrowRangeInclusion R).naturality a.hom
  apply (cancel_mono ι).1
  change (c ≫ (e.app ((actualArrowRangeFunctor R).obj f)).hom) ≫ ι =
    (actualArrowRangeFunctor R).map a.hom ≫ ι
  calc
    (c ≫ (e.app ((actualArrowRangeFunctor R).obj f)).hom) ≫ ι =
        c ≫ ((e.app ((actualArrowRangeFunctor R).obj f)).hom ≫ ι) :=
      Category.assoc _ _ _
    _ = c ≫ (F.map ι ≫ (e.app f.right).hom) := congrArg (fun q => c ≫ q) he.symm
    _ = (c ≫ F.map ι) ≫ (e.app f.right).hom := (Category.assoc _ _ _).symm
    _ = ι' ≫ (e.app f.right).hom := by rw [hc]
    _ = (actualArrowRangeFunctor R).map a.hom ≫ ι := ha.symm

/-- **The inverse identity-restriction range comparison is fixed by the same native maps.**
The inverse comparison equals the native identity restriction on the original
range followed by the inverse range-functor image of the native arrow Iso.
No inverse coefficient map is assumed independently.

Fix a ring $R$, an original $f:M\to_R N$ in $\mathsf{Mod}_R^v$, and
$A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$. Let $e$ be native identity scalar restriction
and $a=\operatorname{Arrow.isoOfNatIso}(e,f)$ its actual arrow isomorphism.

Source: derived here.
-/
theorem actualArrowRangeRestrictScalarsIso_identity_inverse
    (f : Arrow (ModuleCat.{v} R)) :
    ((actualArrowRangeRestrictScalarsIso (RingHom.id R)).app f).inv =
      ((restrictScalarsId R).app ((actualArrowRangeFunctor R).obj f)).hom ≫
        ((actualArrowRangeFunctor R).mapIso (actualArrowRestrictScalarsIdIso R f)).inv := by
  let e := (actualArrowRangeRestrictScalarsIso (RingHom.id R)).app f
  let a := (actualArrowRangeFunctor R).mapIso (actualArrowRestrictScalarsIdIso R f)
  let r := ((restrictScalarsId R).app ((actualArrowRangeFunctor R).obj f)).hom
  have h : e.hom ≫ r = a.hom := actualArrowRangeRestrictScalarsIso_identity R f
  apply (cancel_epi e.hom).1
  change e.hom ≫ e.inv = e.hom ≫ (r ≫ a.inv)
  rw [Iso.hom_inv_id, ← Category.assoc, h, Iso.hom_inv_id]

end ModuleCat
