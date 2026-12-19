/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteImageCoefficientOriginalRangeCurried
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Original range comparison natural in both actual variables

Native uncurrying retains the actual coefficient morphism and original arrow
square together. Its maps use the original coefficient square followed by the
original arrow transport. The earned comparison is a natural Iso on this product.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open scoped CategoryTheory.Prod

namespace ModuleCat

universe uS uR v w
variable (S : Type uS) (R : Type uR) [Ring S] [Ring R]

/-- **The first actual two-variable model forms the original range after transport.**
For $(F,f)$, transport the original arrow by $F$ and form $A_R(Ff)=\operatorname{range}(Ff)$.
The product domain keeps the actual coefficient transformation and original arrow square.

Fix rings $S,R$ and the full category $P$ of actual coefficient functors
$F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan limit and span colimit.
Coefficient morphisms are arbitrary natural transformations and original arrows lie in
$\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
def actualFiniteImageCoefficientRangeAfterBifunctor :
    ActualFiniteImageCoefficient (S := S) (R := R) ×
        Arrow (ModuleCat.{v} S) ⥤ ModuleCat.{w} R :=
  uncurry.obj (actualFiniteImageCoefficientRangeAfter (S := S) (R := R))

/-- **The second actual two-variable model transports the original range.**
For $(F,f)$, first form $A_S(f)=\operatorname{range}f$ and then apply the actual functor $F$.
Native uncurrying retains the original object and both actual variable maps.

Fix rings $S,R$ and the full category $P$ of actual coefficient functors
$F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan limit and span colimit.
Coefficient morphisms are arbitrary natural transformations and original arrows lie in
$\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
def actualFiniteImageCoefficientRangeBeforeBifunctor :
    ActualFiniteImageCoefficient (S := S) (R := R) ×
        Arrow (ModuleCat.{v} S) ⥤ ModuleCat.{w} R :=
  uncurry.obj (actualFiniteImageCoefficientRangeBefore (S := S) (R := R))

/-- **The earned original range comparison is natural in both actual variables.**
Native uncurrying transports the earned curried comparison to a natural Iso
on $P\times\operatorname{Arrow}(\mathsf{Mod}_S^v)$. No mixed-variable square is assumed.

Fix rings $S,R$ and the full category $P$ of actual coefficient functors
$F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan limit and span colimit.
Coefficient morphisms are arbitrary natural transformations and original arrows lie in
$\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
def actualFiniteImageCoefficientRangeBifunctorIso :
    actualFiniteImageCoefficientRangeAfterBifunctor (S := S) (R := R) ≅
      actualFiniteImageCoefficientRangeBeforeBifunctor (S := S) (R := R) :=
  uncurry.mapIso (actualFiniteImageCoefficientRangeIso (S := S) (R := R))

/-- **The original pair component is the unchanged earned comparison.**
At an actual coefficient $F$ and original arrow $f$, the product comparison
is exactly the earned component on $F.obj$, with all original models retained.

Fix rings $S,R$ and the full category $P$ of actual coefficient functors
$F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan limit and span colimit.
Coefficient morphisms are arbitrary natural transformations and original arrows lie in
$\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
@[simp]
theorem actualFiniteImageCoefficientRangeBifunctorIso_app
    (F : ActualFiniteImageCoefficient (S := S) (R := R))
    (f : Arrow (ModuleCat.{v} S)) :
    (actualFiniteImageCoefficientRangeBifunctorIso (S := S) (R := R)).app (F, f) =
      (actualArrowRangeExactFunctorIso F.obj).app f :=
  rfl

/-- **The transported two-variable map uses the actual coefficient square and arrow transport.**
For $\theta:F\to G$ in $P$ and $\alpha:f\to g$ an original arrow square,
the native map first uses $\theta$ at $f$ and then the original square under $G$.

Fix rings $S,R$ and the full category $P$ of actual coefficient functors
$F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan limit and span colimit.
Coefficient morphisms are arbitrary natural transformations and original arrows lie in
$\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
theorem actualFiniteImageCoefficientRangeAfterBifunctor_map
    (F G : ActualFiniteImageCoefficient (S := S) (R := R))
    {f g : Arrow (ModuleCat.{v} S)} (θ : F ⟶ G) (α : f ⟶ g) :
    (actualFiniteImageCoefficientRangeAfterBifunctor (S := S) (R := R)).map (θ ×ₘ α) =
      (actualArrowRangeFunctor R).map (actualArrowCoefficientSquare F.obj G.obj θ.hom f) ≫
        (actualArrowRangeFunctor R).map (G.obj.mapArrow.map α) :=
  rfl

/-- **The other two-variable map uses the actual coefficient component on the original model.**
For $\theta:F\to G$ and $\alpha:f\to g$, first use the actual component
of $\theta$ on the original model of $f$, then $G$ of its original arrow transport.

Fix rings $S,R$ and the full category $P$ of actual coefficient functors
$F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan limit and span colimit.
Coefficient morphisms are arbitrary natural transformations and original arrows lie in
$\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
theorem actualFiniteImageCoefficientRangeBeforeBifunctor_map
    (F G : ActualFiniteImageCoefficient (S := S) (R := R))
    {f g : Arrow (ModuleCat.{v} S)} (θ : F ⟶ G) (α : f ⟶ g) :
    (actualFiniteImageCoefficientRangeBeforeBifunctor (S := S) (R := R)).map (θ ×ₘ α) =
      θ.hom.app ((actualArrowRangeFunctor S).obj f) ≫
        G.obj.map ((actualArrowRangeFunctor S).map α) :=
  rfl

/-- **The earned comparison satisfies the actual mixed coefficient and arrow square.**
For arbitrary $\theta:F\to G$ and original $\alpha:f\to g$, compare both
routes through the unchanged earned components at $(F,f)$ and $(G,g)$.
The native product naturality proves the equation without coefficient invertibility.

Fix rings $S,R$ and the full category $P$ of actual coefficient functors
$F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan limit and span colimit.
Coefficient morphisms are arbitrary natural transformations and original arrows lie in
$\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
theorem actualFiniteImageCoefficientRangeBifunctorIso_pair_naturality
    (F G : ActualFiniteImageCoefficient (S := S) (R := R))
    {f g : Arrow (ModuleCat.{v} S)} (θ : F ⟶ G) (α : f ⟶ g) :
    (actualArrowRangeFunctor R).map (actualArrowCoefficientSquare F.obj G.obj θ.hom f) ≫
        (actualArrowRangeFunctor R).map (G.obj.mapArrow.map α) ≫
        ((actualArrowRangeExactFunctorIso G.obj).app g).hom =
      ((actualArrowRangeExactFunctorIso F.obj).app f).hom ≫
        θ.hom.app ((actualArrowRangeFunctor S).obj f) ≫
          G.obj.map ((actualArrowRangeFunctor S).map α) := by
  have h := (actualFiniteImageCoefficientRangeBifunctorIso
    (S := S) (R := R)).hom.naturality (θ ×ₘ α)
  change ((actualArrowRangeFunctor R).map
      (actualArrowCoefficientSquare F.obj G.obj θ.hom f) ≫
      (actualArrowRangeFunctor R).map (G.obj.mapArrow.map α)) ≫
      ((actualArrowRangeExactFunctorIso G.obj).app g).hom =
    ((actualArrowRangeExactFunctorIso F.obj).app f).hom ≫
      (θ.hom.app ((actualArrowRangeFunctor S).obj f) ≫
        G.obj.map ((actualArrowRangeFunctor S).map α)) at h
  simpa only [Category.assoc] using h

/-- **The inverse comparison satisfies the same actual mixed-variable square.**
For the same actual $\theta$ and $\alpha$, use the native inverse comparison
on the unchanged product models. Its naturality retains the coefficient and
arrow maps in the inverse order, with no inverse coefficient component assumption.

Fix rings $S,R$ and the full category $P$ of actual coefficient functors
$F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan limit and span colimit.
Coefficient morphisms are arbitrary natural transformations and original arrows lie in
$\operatorname{Arrow}(\mathsf{Mod}_S^v)$.

Source: derived here.
-/
theorem actualFiniteImageCoefficientRangeBifunctorIso_inverse_pair_naturality
    (F G : ActualFiniteImageCoefficient (S := S) (R := R))
    {f g : Arrow (ModuleCat.{v} S)} (θ : F ⟶ G) (α : f ⟶ g) :
    θ.hom.app ((actualArrowRangeFunctor S).obj f) ≫ G.obj.map ((actualArrowRangeFunctor S).map α) ≫
      ((actualArrowRangeExactFunctorIso G.obj).app g).inv =
    ((actualArrowRangeExactFunctorIso F.obj).app f).inv ≫
      (actualArrowRangeFunctor R).map (actualArrowCoefficientSquare F.obj G.obj θ.hom f) ≫
      (actualArrowRangeFunctor R).map (G.obj.mapArrow.map α) := by
  have h := (actualFiniteImageCoefficientRangeBifunctorIso
    (S := S) (R := R)).inv.naturality (θ ×ₘ α)
  change (θ.hom.app ((actualArrowRangeFunctor S).obj f) ≫
    G.obj.map ((actualArrowRangeFunctor S).map α)) ≫
      ((actualArrowRangeExactFunctorIso G.obj).app g).inv =
    ((actualArrowRangeExactFunctorIso F.obj).app f).inv ≫
      ((actualArrowRangeFunctor R).map (actualArrowCoefficientSquare F.obj G.obj θ.hom f) ≫
        (actualArrowRangeFunctor R).map (G.obj.mapArrow.map α)) at h
  simpa only [Category.assoc] using h

end ModuleCat
