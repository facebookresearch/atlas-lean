/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteImageCoefficientCategory
public import MathlibExt.Algebra.Category.ModuleCat.ArrowExactFunctorRangeCoefficientTransformation
public import Mathlib.CategoryTheory.Whiskering

/-!
# Original range comparisons natural in the coefficient functor

Native functor-category whiskering retains the actual coefficient and arrow
variables. The earned original range comparison is a natural Iso between
the two curried functors on the full category of finite-image coefficients.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace ModuleCat

universe uS uR v w
variable (S : Type uS) (R : Type uR) [Ring S] [Ring R]

/-- **Actual finite-image coefficients act on original arrows through native mapArrowFunctor.**
For fixed rings $S,R$ and independent module carrier worlds, forget the structural
coefficient property and then use the native mapArrowFunctor. An arbitrary
coefficient natural transformation retains its actual two arrow components.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.
For $f:M\to_S N$, write $A_S(f)=\operatorname{range}f$ and $Q_S(f)=M/\ker f$,
with the original native quotient-to-range chart and range inclusion.

Source: derived here.
-/
def actualFiniteImageCoefficientMappedArrows :
    ActualFiniteImageCoefficient (S := S) (R := R) ⥤
      (Arrow (ModuleCat.{v} S) ⥤ Arrow (ModuleCat.{w} R)) :=
  actualFiniteImageCoefficientForget (S := S) (R := R) ⋙
    Functor.mapArrowFunctor (ModuleCat.{v} S) (ModuleCat.{w} R)

/-- **The first actual curried range model takes the range after coefficient transport.**
For $F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving all cospan limits and span
colimits, and original $f:M\to_S N$, its value is $\operatorname{range}(Ff)$.
Native right whiskering retains coefficient and arrow morphisms.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.
For $f:M\to_S N$, write $A_S(f)=\operatorname{range}f$ and $Q_S(f)=M/\ker f$,
with the original native quotient-to-range chart and range inclusion.

Source: derived here.
-/
def actualFiniteImageCoefficientRangeAfter :
    ActualFiniteImageCoefficient (S := S) (R := R) ⥤
      (Arrow (ModuleCat.{v} S) ⥤ ModuleCat.{w} R) :=
  actualFiniteImageCoefficientMappedArrows (S := S) (R := R) ⋙
    (whiskeringRight (Arrow (ModuleCat.{v} S)) (Arrow (ModuleCat.{w} R))
      (ModuleCat.{w} R)).obj (actualArrowRangeFunctor R)

/-- **The second actual curried range model transports the original range object.**
For the same structural coefficient object $F$ and original arrow $f:M\to_S N$,
the value is $F(\operatorname{range}f)$. Native left whiskering retains the
actual coefficient transformation and original range transport.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.
For $f:M\to_S N$, write $A_S(f)=\operatorname{range}f$ and $Q_S(f)=M/\ker f$,
with the original native quotient-to-range chart and range inclusion.

Source: derived here.
-/
def actualFiniteImageCoefficientRangeBefore :
    ActualFiniteImageCoefficient (S := S) (R := R) ⥤
      (Arrow (ModuleCat.{v} S) ⥤ ModuleCat.{w} R) :=
  actualFiniteImageCoefficientForget (S := S) (R := R) ⋙
    (whiskeringLeft (Arrow (ModuleCat.{v} S)) (ModuleCat.{v} S)
      (ModuleCat.{w} R)).obj (actualArrowRangeFunctor S)

/-- **The earned original range comparisons are natural in every actual coefficient.**
For fixed rings $S,R$, the two curried models have values
$\operatorname{range}(Ff)$ and $F(\operatorname{range}f)$. Their native range
comparison is a natural Iso on the full coefficient category, whose morphisms
are arbitrary natural transformations. The component square is derived, not assumed.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.
For $f:M\to_S N$, write $A_S(f)=\operatorname{range}f$ and $Q_S(f)=M/\ker f$,
with the original native quotient-to-range chart and range inclusion.

Source: derived here.
-/
def actualFiniteImageCoefficientRangeIso :
    actualFiniteImageCoefficientRangeAfter (S := S) (R := R) ≅
      actualFiniteImageCoefficientRangeBefore (S := S) (R := R) :=
  NatIso.ofComponents (fun F => actualArrowRangeExactFunctorIso F.obj) (by
    intro F G θ
    apply NatTrans.ext
    funext f
    change (actualArrowRangeFunctor R).map
        (actualArrowCoefficientSquare F.obj G.obj θ.hom f) ≫
          ((actualArrowRangeExactFunctorIso G.obj).app f).hom =
      ((actualArrowRangeExactFunctorIso F.obj).app f).hom ≫
        θ.hom.app ((actualArrowRangeFunctor S).obj f)
    exact actualArrowRangeExactFunctorIso_coefficient_transformation F.obj G.obj θ.hom f)

/-- **Each coefficient component is the earned original range-comparison natural Iso.**
For an actual finite-image coefficient $F$, the curried comparison component is
the original comparison on its unchanged underlying functor. Original module
arrows and all range inclusions are retained.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.
For $f:M\to_S N$, write $A_S(f)=\operatorname{range}f$ and $Q_S(f)=M/\ker f$,
with the original native quotient-to-range chart and range inclusion.

Source: derived here.
-/
@[simp]
theorem actualFiniteImageCoefficientRangeIso_app
    (F : ActualFiniteImageCoefficient (S := S) (R := R)) :
    (actualFiniteImageCoefficientRangeIso (S := S) (R := R)).app F =
      actualArrowRangeExactFunctorIso F.obj :=
  rfl

end ModuleCat
