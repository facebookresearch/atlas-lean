/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowExactFunctorRangeComparison

/-!
# Noninvertible coefficient transformations and original range comparisons

An arbitrary natural transformation θ : F ⟶ G induces its actual arrow square
on every module arrow. For finite-image-preserving F and G, the original range
comparisons intertwine this square with θ on the original range object.
No component of θ is assumed invertible, monic or epic.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u u' v w
variable {R : Type u} {S : Type u'} [Ring R] [Ring S]
  (F G : ModuleCat.{v} S ⥤ ModuleCat.{w} R)
  [∀ {X Y Z : ModuleCat.{v} S} (f : X ⟶ Z) (g : Y ⟶ Z), PreservesLimit (cospan f g) F]
  [∀ {X Y Z : ModuleCat.{v} S} (f : X ⟶ Y) (g : X ⟶ Z), PreservesColimit (span f g) F]
  [∀ {X Y Z : ModuleCat.{v} S} (f : X ⟶ Z) (g : Y ⟶ Z), PreservesLimit (cospan f g) G]
  [∀ {X Y Z : ModuleCat.{v} S} (f : X ⟶ Y) (g : X ⟶ Z), PreservesColimit (span f g) G]
  (θ : F ⟶ G)

/-- **Every actual coefficient transformation determines its original arrow square.**
For rings $S,R$, actual coefficient functors $F,G$ above, an arbitrary
$\theta:F\to G$, and an original $f:M\to_S N$, the induced square has
the actual components $\theta_M,\theta_N$. No invertibility of either is assumed.

Fix rings $S,R$ and $F,G:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan
limit and span colimit, with arbitrary $\theta:F\to G$. For $f:M\to_S N$, put
$A_S(f)=\operatorname{range}f$, $Q_S(f)=M/\ker f$, and let $c_f:Q_S(f)\simeq A_S(f)$ be the chart.

Source: derived here.
-/
def actualArrowCoefficientSquare (f : Arrow (ModuleCat.{v} S)) :
    F.mapArrow.obj f ⟶ G.mapArrow.obj f :=
  ((Functor.mapArrowFunctor (ModuleCat.{v} S) (ModuleCat.{w} R)).map θ).app f

/-- **Original range comparisons intertwine arbitrary actual coefficient transformations.**
For $F,G,\theta,f$ with the structural finite preservation assumptions above,
the range map of the actual coefficient square followed by the comparison for $G$
equals the comparison for $F$ followed by $\theta$ on the original range.
The coefficient transformation may have noninvertible components.

Fix rings $S,R$ and $F,G:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan
limit and span colimit, with arbitrary $\theta:F\to G$. For $f:M\to_S N$, put
$A_S(f)=\operatorname{range}f$, $Q_S(f)=M/\ker f$, and let $c_f:Q_S(f)\simeq A_S(f)$ be the chart.

Source: derived here.
-/
theorem actualArrowRangeExactFunctorIso_coefficient_transformation
    (f : Arrow (ModuleCat.{v} S)) :
    (actualArrowRangeFunctor R).map (actualArrowCoefficientSquare F G θ f) ≫
        ((actualArrowRangeExactFunctorIso G).app f).hom =
      ((actualArrowRangeExactFunctorIso F).app f).hom ≫
        θ.app ((actualArrowRangeFunctor S).obj f) := by
  let a := actualArrowCoefficientSquare F G θ f
  let i := (actualArrowRangeInclusion S).app f
  let i₀ := (actualArrowRangeInclusion R).app (F.mapArrow.obj f)
  let i₁ := (actualArrowRangeInclusion R).app (G.mapArrow.obj f)
  let c₀ := ((actualArrowRangeExactFunctorIso F).app f).hom
  let c₁ := ((actualArrowRangeExactFunctorIso G).app f).hom
  let m := (actualArrowRangeFunctor R).map a
  have h₀ : c₀ ≫ F.map i = i₀ := actualArrowRangeExactFunctorIsoApp_hom_inclusion F f
  have h₁ : c₁ ≫ G.map i = i₁ := actualArrowRangeExactFunctorIsoApp_hom_inclusion G f
  have hm : m ≫ i₁ = i₀ ≫ θ.app f.right := (actualArrowRangeInclusion R).naturality a
  have he : F.map i ≫ θ.app f.right =
      θ.app ((actualArrowRangeFunctor S).obj f) ≫ G.map i := θ.naturality i
  letI : Mono (G.map i) := preserves_mono_of_preservesLimit G i
  apply (cancel_mono (G.map i)).1
  change (m ≫ c₁) ≫ G.map i =
    (c₀ ≫ θ.app ((actualArrowRangeFunctor S).obj f)) ≫ G.map i
  calc
    (m ≫ c₁) ≫ G.map i = m ≫ i₁ := by rw [Category.assoc, h₁]
    _ = i₀ ≫ θ.app f.right := hm
    _ = (c₀ ≫ F.map i) ≫ θ.app f.right := by rw [h₀]
    _ = c₀ ≫ (F.map i ≫ θ.app f.right) := Category.assoc _ _ _
    _ = c₀ ≫ (θ.app ((actualArrowRangeFunctor S).obj f) ≫ G.map i) :=
      congrArg (fun q => c₀ ≫ q) he
    _ = (c₀ ≫ θ.app ((actualArrowRangeFunctor S).obj f)) ≫ G.map i :=
      (Category.assoc _ _ _).symm

end ModuleCat
