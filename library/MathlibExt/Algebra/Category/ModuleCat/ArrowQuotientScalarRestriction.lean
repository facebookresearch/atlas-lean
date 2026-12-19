/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowRangeScalarRestriction
public import MathlibExt.Algebra.Category.ModuleCat.ArrowQuotientRangeNaturalIso
public import Mathlib.CategoryTheory.Whiskering

/-!
# Native kernel-quotient models under scalar restriction

The literal kernel-quotient functor is connected to the literal range
functor by native first-isomorphism charts. Composing those charts with
the earned range comparison for an arbitrary scalar restriction produces
the quotient comparison, as a natural Iso on actual module arrows.

Its characteristic preserves the actual chart and subtype maps. No
quotient comparison, invertible ring homomorphism or flatness hypothesis
is an input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u u' v
variable {R : Type u} {S : Type u'} [Ring R] [Ring S] (σ : R →+* S)

/-- **Scalar restriction earns the literal kernel-quotient natural Iso.**
For rings $R,S$, an arbitrary homomorphism $\sigma:R\to S$, and
$F=\operatorname{restrictScalars}\sigma$, the native first-isomorphism charts
and earned range comparison give
$Q_R\circ F.mapArrow\simeq F\circ Q_S$, where $Q(f)=M/\ker f$.
The construction retains the actual arrow and coefficient carriers.

Source: derived here.
-/
def actualArrowKernelQuotientRestrictScalarsIso :
    (restrictScalars σ : ModuleCat.{v} S ⥤ ModuleCat.{v} R).mapArrow ⋙
        actualArrowKernelQuotientFunctor R ≅
      actualArrowKernelQuotientFunctor S ⋙ restrictScalars σ :=
  Functor.isoWhiskerLeft (restrictScalars σ).mapArrow
      (actualArrowKernelQuotientRangeIso R) ≪≫
    actualArrowRangeRestrictScalarsIso σ ≪≫
      Functor.isoWhiskerRight (actualArrowKernelQuotientRangeIso S).symm (restrictScalars σ)

/-- **Each actual quotient comparison is the three native chart/comparison legs.**
For an original arrow $f:M\to_S N$, its component first applies the native
chart for $Ff$, then the earned range comparison, then the inverse of
$F$ of the native chart for $f$. All three legs are derived from actual data.

Source: derived here.
-/
@[simp]
theorem actualArrowKernelQuotientRestrictScalarsIso_app
    (f : Arrow (ModuleCat.{v} S)) :
    (actualArrowKernelQuotientRestrictScalarsIso σ).app f =
      (actualArrowKernelQuotientRangeIso R).app ((restrictScalars σ).mapArrow.obj f) ≪≫
        (actualArrowRangeRestrictScalarsIso σ).app f ≪≫
          ((restrictScalars σ).mapIso ((actualArrowKernelQuotientRangeIso S).app f)).symm :=
  rfl

/-- **The actual quotient comparison intertwines the original native range charts.**
For $R,S,\sigma,F$ and $f$ as above, its forward map followed by $F$ of
the chart at $f$ equals the chart at $Ff$ followed by the earned range map.
No desired chart square is supplied as a hypothesis.

Source: derived here.
-/
@[reassoc]
theorem actualArrowKernelQuotientRestrictScalarsIso_hom_chart
    (f : Arrow (ModuleCat.{v} S)) :
    ((actualArrowKernelQuotientRestrictScalarsIso σ).app f).hom ≫
        (restrictScalars σ).map ((actualArrowKernelQuotientRangeIso S).app f).hom =
      ((actualArrowKernelQuotientRangeIso R).app ((restrictScalars σ).mapArrow.obj f)).hom ≫
        ((actualArrowRangeRestrictScalarsIso σ).app f).hom := by
  rw [actualArrowKernelQuotientRestrictScalarsIso_app]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id, Category.comp_id]

/-- **The actual quotient comparison preserves the original chart-to-target reader.**
For the same actual arrow, follow the quotient comparison by $F$ of its
native quotient-to-range chart and original range inclusion. This equals
the native chart and original range inclusion for $Ff$, on the actual target.

Source: derived here.
-/
theorem actualArrowKernelQuotientRestrictScalarsIso_hom_target_reader
    (f : Arrow (ModuleCat.{v} S)) :
    ((actualArrowKernelQuotientRestrictScalarsIso σ).app f).hom ≫
        (restrictScalars σ).map ((actualArrowKernelQuotientRangeIso S).app f).hom ≫
        (restrictScalars σ).map ((actualArrowRangeInclusion S).app f) =
      ((actualArrowKernelQuotientRangeIso R).app ((restrictScalars σ).mapArrow.obj f)).hom ≫
        (actualArrowRangeInclusion R).app ((restrictScalars σ).mapArrow.obj f) := by
  rw [← Category.assoc, actualArrowKernelQuotientRestrictScalarsIso_hom_chart]
  rw [Category.assoc, actualArrowRangeRestrictScalarsIsoApp_hom_inclusion]

/-- **The quotient comparison is natural under every actual coefficient square.**
For $\alpha:f\to g$ over $S$, quotient transport for $F\alpha$ followed by
the comparison at $g$ equals the comparison at $f$ followed by $F$ of
the original quotient transport. The maps are the actual source coefficients.

Source: derived here.
-/
theorem actualArrowKernelQuotientRestrictScalarsIso_naturality
    {f g : Arrow (ModuleCat.{v} S)} (α : f ⟶ g) :
    (actualArrowKernelQuotientFunctor R).map ((restrictScalars σ).mapArrow.map α) ≫
        ((actualArrowKernelQuotientRestrictScalarsIso σ).app g).hom =
      ((actualArrowKernelQuotientRestrictScalarsIso σ).app f).hom ≫
        (restrictScalars σ).map ((actualArrowKernelQuotientFunctor S).map α) :=
  (actualArrowKernelQuotientRestrictScalarsIso σ).hom.naturality α

/-- **The inverse quotient comparison is natural with the same original coefficient maps.**
For the same $\alpha:f\to g$, $F$ of the original quotient transport followed
by the inverse comparison equals the inverse comparison followed by quotient
transport for $F\alpha$, without any new inverse coefficient-map assumption.

Source: derived here.
-/
theorem actualArrowKernelQuotientRestrictScalarsIso_inv_naturality
    {f g : Arrow (ModuleCat.{v} S)} (α : f ⟶ g) :
    (restrictScalars σ).map ((actualArrowKernelQuotientFunctor S).map α) ≫
        ((actualArrowKernelQuotientRestrictScalarsIso σ).app g).inv =
      ((actualArrowKernelQuotientRestrictScalarsIso σ).app f).inv ≫
        (actualArrowKernelQuotientFunctor R).map ((restrictScalars σ).mapArrow.map α) :=
  (actualArrowKernelQuotientRestrictScalarsIso σ).inv.naturality α

end ModuleCat
