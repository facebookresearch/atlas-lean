/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowExactFunctorRangeComparison
public import MathlibExt.Algebra.Category.ModuleCat.ArrowQuotientRangeNaturalIso
public import Mathlib.CategoryTheory.Whiskering

/-!
# Literal kernel quotient comparisons for finite-image coefficient functors

An actual module coefficient functor preserving native finite cospan limits
and span colimits earns the literal range comparison. Composing with native
first-isomorphism charts gives the literal quotient comparison and its
original chart characteristic, with no expected quotient Iso as an input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u u' v w
variable {R : Type u} {S : Type u'} [Ring R] [Ring S]
  (F : ModuleCat.{v} S ⥤ ModuleCat.{w} R)
  [∀ {X Y Z : ModuleCat.{v} S} (f : X ⟶ Z) (g : Y ⟶ Z), PreservesLimit (cospan f g) F]
  [∀ {X Y Z : ModuleCat.{v} S} (f : X ⟶ Y) (g : X ⟶ Z), PreservesColimit (span f g) F]

/-- **Finite image preservation earns the literal quotient natural Iso.**
For actual $F:\operatorname{ModuleCat}_S^v\to\operatorname{ModuleCat}_R^w$
preserving finite cospan limits and span colimits, native first-isomorphism
charts and the earned range comparison give $Q_R\circ F.mapArrow\simeq F\circ Q_S$.
Here $Q(f)=M/\ker f$, with original source and target module carriers retained.

Fix rings $S,R$ and $F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan
limit and span colimit. For $f:M\to_S N$, set $A_S(f)=\operatorname{range}f$,
$Q_S(f)=M/\ker f$, with native inclusion $i_f:A_S(f)\to N$ and chart $c_f:Q_S(f)\simeq A_S(f)$.

Source: derived here.
-/
def actualArrowKernelQuotientExactFunctorIso :
    F.mapArrow ⋙ actualArrowKernelQuotientFunctor R ≅ actualArrowKernelQuotientFunctor S ⋙ F :=
  Functor.isoWhiskerLeft F.mapArrow (actualArrowKernelQuotientRangeIso R) ≪≫
    actualArrowRangeExactFunctorIso F ≪≫
      Functor.isoWhiskerRight (actualArrowKernelQuotientRangeIso S).symm F

/-- **The actual quotient comparison component is exactly the three native legs.**
For an original arrow $f:M\to_S N$, the component is the chart for $Ff$,
then the earned range comparison for $F$, then the inverse of $F$ of the
native chart for $f$. No quotient replacement data is supplied.

Fix rings $S,R$ and $F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan
limit and span colimit. For $f:M\to_S N$, set $A_S(f)=\operatorname{range}f$,
$Q_S(f)=M/\ker f$, with native inclusion $i_f:A_S(f)\to N$ and chart $c_f:Q_S(f)\simeq A_S(f)$.

Source: derived here.
-/
@[simp]
theorem actualArrowKernelQuotientExactFunctorIso_app
    (f : Arrow (ModuleCat.{v} S)) :
    (actualArrowKernelQuotientExactFunctorIso F).app f =
      (actualArrowKernelQuotientRangeIso R).app (F.mapArrow.obj f) ≪≫
        (actualArrowRangeExactFunctorIso F).app f ≪≫
          (F.mapIso ((actualArrowKernelQuotientRangeIso S).app f)).symm :=
  rfl

/-- **The finite-image quotient comparison intertwines the original native charts.**
For $F,f$ and the structural finite preservation assumptions above, the actual
quotient comparison followed by $F$ of the chart at $f$ equals the chart at
$Ff$ followed by the earned range comparison. This square is a derived result.

Fix rings $S,R$ and $F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan
limit and span colimit. For $f:M\to_S N$, set $A_S(f)=\operatorname{range}f$,
$Q_S(f)=M/\ker f$, with native inclusion $i_f:A_S(f)\to N$ and chart $c_f:Q_S(f)\simeq A_S(f)$.

Source: derived here.
-/
@[reassoc]
theorem actualArrowKernelQuotientExactFunctorIso_hom_chart
    (f : Arrow (ModuleCat.{v} S)) :
    ((actualArrowKernelQuotientExactFunctorIso F).app f).hom ≫
        F.map ((actualArrowKernelQuotientRangeIso S).app f).hom =
      ((actualArrowKernelQuotientRangeIso R).app (F.mapArrow.obj f)).hom ≫
        ((actualArrowRangeExactFunctorIso F).app f).hom := by
  rw [actualArrowKernelQuotientExactFunctorIso_app]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id, Category.comp_id]

/-- **The actual quotient comparison is natural under every original arrow square.**
For $\alpha:f\to g$ in $\operatorname{ModuleCat}_S^v$, quotient transport for
$F\alpha$ followed by the comparison at $g$ equals the comparison at $f$
followed by $F$ of the original quotient transport. Structural preservation
assumptions remain explicit; the coefficient square is not an input.

Fix rings $S,R$ and $F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan
limit and span colimit. For $f:M\to_S N$, set $A_S(f)=\operatorname{range}f$,
$Q_S(f)=M/\ker f$, with native inclusion $i_f:A_S(f)\to N$ and chart $c_f:Q_S(f)\simeq A_S(f)$.

Source: derived here.
-/
theorem actualArrowKernelQuotientExactFunctorIso_naturality
    {f g : Arrow (ModuleCat.{v} S)} (α : f ⟶ g) :
    (actualArrowKernelQuotientFunctor R).map (F.mapArrow.map α) ≫
        ((actualArrowKernelQuotientExactFunctorIso F).app g).hom =
      ((actualArrowKernelQuotientExactFunctorIso F).app f).hom ≫
        F.map ((actualArrowKernelQuotientFunctor S).map α) :=
  (actualArrowKernelQuotientExactFunctorIso F).hom.naturality α

end ModuleCat
