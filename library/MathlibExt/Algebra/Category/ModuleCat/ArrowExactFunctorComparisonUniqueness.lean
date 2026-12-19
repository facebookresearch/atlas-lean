/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowExactFunctorQuotientComparison

/-!
# Intrinsic characteristic uniqueness of original coefficient comparisons

For a module coefficient functor preserving finite cospan limits and span
colimits, the original range comparison is uniquely determined by its subtype
characteristic. The literal quotient comparison is uniquely determined after
the native first-isomorphism chart. Neither uniqueness statement assumes an Iso.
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

/-- **The original range comparison is uniquely determined by its actual subtype equation.**
For an original $f:M\to_S N$ and finite-image-preserving $F$ as above, let
$u:\operatorname{range}(Ff)\to_R F(\operatorname{range}f)$ be any actual map.
If $u$ followed by $F$ of the original subtype equals the subtype of $Ff$,
then $u$ is the earned native range comparison. No invertibility of $u$ is assumed.

Fix rings $S,R$ and $F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan
limit and span colimit. For $f:M\to_S N$, set $A_S(f)=\operatorname{range}f$,
$Q_S(f)=M/\ker f$, with native inclusion $i_f:A_S(f)\to N$ and chart $c_f:Q_S(f)\simeq A_S(f)$.

Source: derived here.
-/
theorem actualArrowRangeExactFunctorIsoApp_hom_unique
    (f : Arrow (ModuleCat.{v} S))
    (u : (actualArrowRangeFunctor R).obj (F.mapArrow.obj f) ⟶
      F.obj ((actualArrowRangeFunctor S).obj f))
    (hu : u ≫ F.map ((actualArrowRangeInclusion S).app f) =
      (actualArrowRangeInclusion R).app (F.mapArrow.obj f)) :
    u = (actualArrowRangeExactFunctorIsoApp F f).hom := by
  let i := (actualArrowRangeInclusion S).app f
  letI : Mono (F.map i) := preserves_mono_of_preservesLimit F i
  apply (cancel_mono (F.map i)).1
  exact hu.trans (actualArrowRangeExactFunctorIsoApp_hom_inclusion F f).symm

/-- **The literal quotient comparison is uniquely determined by its actual chart equation.**
For the same $F,f$, let $u:Q_R(Ff)\to_R F(Q_Sf)$ be an actual map. If $u$
followed by $F$ of the native first-isomorphism chart equals the chart of $Ff$
followed by the original range comparison, then $u$ is the earned quotient map.
This is a characteristic criterion, with no expected quotient Iso assumed.

Fix rings $S,R$ and $F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan
limit and span colimit. For $f:M\to_S N$, set $A_S(f)=\operatorname{range}f$,
$Q_S(f)=M/\ker f$, with native inclusion $i_f:A_S(f)\to N$ and chart $c_f:Q_S(f)\simeq A_S(f)$.

Source: derived here.
-/
theorem actualArrowKernelQuotientExactFunctorIso_hom_unique
    (f : Arrow (ModuleCat.{v} S))
    (u : (actualArrowKernelQuotientFunctor R).obj (F.mapArrow.obj f) ⟶
      F.obj ((actualArrowKernelQuotientFunctor S).obj f))
    (hu : u ≫ F.map ((actualArrowKernelQuotientRangeIso S).app f).hom =
      ((actualArrowKernelQuotientRangeIso R).app (F.mapArrow.obj f)).hom ≫
        ((actualArrowRangeExactFunctorIso F).app f).hom) :
    u = ((actualArrowKernelQuotientExactFunctorIso F).app f).hom := by
  apply (cancel_mono (F.map ((actualArrowKernelQuotientRangeIso S).app f).hom)).1
  exact hu.trans (actualArrowKernelQuotientExactFunctorIso_hom_chart F f).symm

/-- **Original subtype equations give equality of complete range natural transformations.**
For the actual finite-image-preserving $F$, suppose an actual natural
transformation has the original subtype characteristic at every arrow.
Each component is the earned comparison, so the whole transformation equals
the hom of the native range-comparison natural Iso.

Fix rings $S,R$ and $F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan
limit and span colimit. For $f:M\to_S N$, set $A_S(f)=\operatorname{range}f$,
$Q_S(f)=M/\ker f$, with native inclusion $i_f:A_S(f)\to N$ and chart $c_f:Q_S(f)\simeq A_S(f)$.

Source: derived here.
-/
theorem actualArrowRangeExactFunctorIso_hom_natTrans_unique
    (u : F.mapArrow ⋙ actualArrowRangeFunctor R ⟶ actualArrowRangeFunctor S ⋙ F)
    (hu : ∀ f : Arrow (ModuleCat.{v} S),
      u.app f ≫ F.map ((actualArrowRangeInclusion S).app f) =
        (actualArrowRangeInclusion R).app (F.mapArrow.obj f)) :
    u = (actualArrowRangeExactFunctorIso F).hom := by
  apply NatTrans.ext
  funext f
  exact actualArrowRangeExactFunctorIsoApp_hom_unique F f (u.app f) (hu f)

/-- **Original chart equations give equality of complete quotient natural transformations.**
For the same $F$, if an actual natural transformation from $Q_R(F-)$ to $F(Q_S-)$
has the original chart characteristic at every arrow, it equals the hom of
the earned native quotient-comparison natural Iso. No component Iso is an input.

Fix rings $S,R$ and $F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan
limit and span colimit. For $f:M\to_S N$, set $A_S(f)=\operatorname{range}f$,
$Q_S(f)=M/\ker f$, with native inclusion $i_f:A_S(f)\to N$ and chart $c_f:Q_S(f)\simeq A_S(f)$.

Source: derived here.
-/
theorem actualArrowKernelQuotientExactFunctorIso_hom_natTrans_unique
    (u : F.mapArrow ⋙ actualArrowKernelQuotientFunctor R ⟶
      actualArrowKernelQuotientFunctor S ⋙ F)
    (hu : ∀ f : Arrow (ModuleCat.{v} S),
      u.app f ≫ F.map ((actualArrowKernelQuotientRangeIso S).app f).hom =
        ((actualArrowKernelQuotientRangeIso R).app (F.mapArrow.obj f)).hom ≫
          ((actualArrowRangeExactFunctorIso F).app f).hom) :
    u = (actualArrowKernelQuotientExactFunctorIso F).hom := by
  apply NatTrans.ext
  funext f
  exact actualArrowKernelQuotientExactFunctorIso_hom_unique F f (u.app f) (hu f)

end ModuleCat
