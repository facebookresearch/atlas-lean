/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteImageCoefficientOriginalRangeCurried
public import MathlibExt.Algebra.Category.ModuleCat.ArrowExactFunctorQuotientCoefficientTransformation

/-!
# Literal kernel quotient comparisons natural in the coefficient functor

Native functor-category whiskering retains the original module arrows and
literal kernel quotients. The earned quotient comparison is a natural Iso
on the full category of finite-image coefficients, including noninvertible maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace ModuleCat

universe uS uR v w
variable (S : Type uS) (R : Type uR) [Ring S] [Ring R]

/-- **The first curried quotient model forms the original kernel quotient after transport.**
For rings $S,R$, an actual structural coefficient $F$ and original $f:M\to_S N$,
the value is the literal source quotient of $Ff$ by its kernel. Native right
whiskering retains actual coefficient and arrow maps.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.
For $f:M\to_S N$, write $A_S(f)=\operatorname{range}f$ and $Q_S(f)=M/\ker f$,
with the original native quotient-to-range chart and range inclusion.

Source: derived here.
-/
def actualFiniteImageCoefficientQuotientAfter :
    ActualFiniteImageCoefficient (S := S) (R := R) ⥤
      (Arrow (ModuleCat.{v} S) ⥤ ModuleCat.{w} R) :=
  actualFiniteImageCoefficientMappedArrows (S := S) (R := R) ⋙
    (whiskeringRight (Arrow (ModuleCat.{v} S)) (Arrow (ModuleCat.{w} R))
      (ModuleCat.{w} R)).obj (actualArrowKernelQuotientFunctor R)

/-- **The second curried quotient model transports the original quotient object.**
For the same rings and actual coefficient $F$, an original $f:M\to_S N$ has
value $F(M/\ker f)$. Native left whiskering retains arbitrary coefficient
natural transformations and the actual original quotient maps.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.
For $f:M\to_S N$, write $A_S(f)=\operatorname{range}f$ and $Q_S(f)=M/\ker f$,
with the original native quotient-to-range chart and range inclusion.

Source: derived here.
-/
def actualFiniteImageCoefficientQuotientBefore :
    ActualFiniteImageCoefficient (S := S) (R := R) ⥤
      (Arrow (ModuleCat.{v} S) ⥤ ModuleCat.{w} R) :=
  actualFiniteImageCoefficientForget (S := S) (R := R) ⋙
    (whiskeringLeft (Arrow (ModuleCat.{v} S)) (ModuleCat.{v} S)
      (ModuleCat.{w} R)).obj (actualArrowKernelQuotientFunctor S)

/-- **Earned literal quotient comparisons are natural in all actual finite-image coefficients.**
For fixed rings $S,R$, these curried models have values $Q_R(Ff)$ and $F(Q_Sf)$,
where $Q(f)=M/\ker f$. Native first-isomorphism charts and the derived arbitrary
coefficient-transformation square give a natural Iso on the full coefficient category.
No coefficient component is assumed invertible and no quotient square is an input.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.
For $f:M\to_S N$, write $A_S(f)=\operatorname{range}f$ and $Q_S(f)=M/\ker f$,
with the original native quotient-to-range chart and range inclusion.

Source: derived here.
-/
def actualFiniteImageCoefficientQuotientIso :
    actualFiniteImageCoefficientQuotientAfter (S := S) (R := R) ≅
      actualFiniteImageCoefficientQuotientBefore (S := S) (R := R) :=
  NatIso.ofComponents (fun F => actualArrowKernelQuotientExactFunctorIso F.obj) (by
    intro F G θ
    apply NatTrans.ext
    funext f
    change (actualArrowKernelQuotientFunctor R).map
        (actualArrowCoefficientSquare F.obj G.obj θ.hom f) ≫
          ((actualArrowKernelQuotientExactFunctorIso G.obj).app f).hom =
      ((actualArrowKernelQuotientExactFunctorIso F.obj).app f).hom ≫
        θ.hom.app ((actualArrowKernelQuotientFunctor S).obj f)
    exact actualArrowKernelQuotientExactFunctorIso_coefficient_transformation
      F.obj G.obj θ.hom f)

/-- **Each coefficient component retains the earned literal kernel-quotient comparison.**
For an actual finite-image coefficient object $F$, the curried component is the
original natural Iso of its unchanged functor. The original quotient model and
all native first-isomorphism charts are retained.

Fix rings $S,R$ and the native full category $P$ of actual
$\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ coefficient functors preserving every cospan limit
and span colimit. All coefficient natural transformations remain morphisms of $P$.
For $f:M\to_S N$, write $A_S(f)=\operatorname{range}f$ and $Q_S(f)=M/\ker f$,
with the original native quotient-to-range chart and range inclusion.

Source: derived here.
-/
@[simp]
theorem actualFiniteImageCoefficientQuotientIso_app
    (F : ActualFiniteImageCoefficient (S := S) (R := R)) :
    (actualFiniteImageCoefficientQuotientIso (S := S) (R := R)).app F =
      actualArrowKernelQuotientExactFunctorIso F.obj :=
  rfl

end ModuleCat
