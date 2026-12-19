/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteImageFunctorCompositionPreservation

public import MathlibExt.Algebra.Category.ModuleCat.ArrowExactFunctorRangeComparison

/-!
# Composing actual finite-image module coefficient functors

For composable coefficient functors F and G preserving the specified finite
shapes, the original range comparison of F ⋙ G equals the two successive
comparisons. The native mapArrow composite retains the original arrow.
The proof compares the two maps through the original monic range inclusion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u u' u'' v w w'
variable {R : Type u} {S : Type u'} {T : Type u''} [Ring R] [Ring S] [Ring T]
  (F : ModuleCat.{v} T ⥤ ModuleCat.{w} S)
  (G : ModuleCat.{w} S ⥤ ModuleCat.{w'} R)
  [∀ {X Y Z : ModuleCat.{v} T} (f : X ⟶ Z) (g : Y ⟶ Z), PreservesLimit (cospan f g) F]
  [∀ {X Y Z : ModuleCat.{v} T} (f : X ⟶ Y) (g : X ⟶ Z), PreservesColimit (span f g) F]
  [∀ {X Y Z : ModuleCat.{w} S} (f : X ⟶ Z) (g : Y ⟶ Z), PreservesLimit (cospan f g) G]
  [∀ {X Y Z : ModuleCat.{w} S} (f : X ⟶ Y) (g : X ⟶ Z), PreservesColimit (span f g) G]

/-- **The original range comparison is coherent under actual coefficient-functor composition.**
For rings $T,S,R$, actual $F:\operatorname{ModuleCat}_T^v\to\operatorname{ModuleCat}_S^w$,
$G:\operatorname{ModuleCat}_S^w\to\operatorname{ModuleCat}_R^{w'}$, and their specified
finite preservation hypotheses, the range comparison for $G\circ F$
equals the comparison for $G$ on $Ff$, followed by $G$ of the comparison for $F$.
The original arrow and all target maps are retained.

Fix rings $T,S,R$ and composable $F:\mathsf{Mod}_T^v\to\mathsf{Mod}_S^w$,
$G:\mathsf{Mod}_S^w\to\mathsf{Mod}_R^{w'}$, preserving every cospan limit and span colimit.
For $f:M\to_T N$, set $A_T(f)=\operatorname{range}f$, $Q_T(f)=M/\ker f$, with the native chart.

Source: derived here.
-/
theorem actualArrowRangeExactFunctorIso_composition
    (f : Arrow (ModuleCat.{v} T)) :
    ((actualArrowRangeExactFunctorIso (F ⋙ G)).app f).hom =
      ((actualArrowRangeExactFunctorIso G).app (F.mapArrow.obj f)).hom ≫
        G.map ((actualArrowRangeExactFunctorIso F).app f).hom := by
  let i := (actualArrowRangeInclusion T).app f
  let i₁ := (actualArrowRangeInclusion S).app (F.mapArrow.obj f)
  let i₂ := (actualArrowRangeInclusion R).app ((F ⋙ G).mapArrow.obj f)
  let c₀ := ((actualArrowRangeExactFunctorIso (F ⋙ G)).app f).hom
  let c₁ := ((actualArrowRangeExactFunctorIso F).app f).hom
  let c₂ := ((actualArrowRangeExactFunctorIso G).app (F.mapArrow.obj f)).hom
  have h₀ : c₀ ≫ G.map (F.map i) = i₂ :=
    actualArrowRangeExactFunctorIsoApp_hom_inclusion (F ⋙ G) f
  have h₁ : c₁ ≫ F.map i = i₁ := actualArrowRangeExactFunctorIsoApp_hom_inclusion F f
  have h₂ : c₂ ≫ G.map i₁ = i₂ :=
    actualArrowRangeExactFunctorIsoApp_hom_inclusion G (F.mapArrow.obj f)
  have hg : G.map c₁ ≫ G.map (F.map i) = G.map i₁ :=
    (G.map_comp _ _).symm.trans (congrArg (fun q => G.map q) h₁)
  letI : Mono (G.map (F.map i)) := preserves_mono_of_preservesLimit (F ⋙ G) i
  apply (cancel_mono (G.map (F.map i))).1
  change c₀ ≫ G.map (F.map i) = (c₂ ≫ G.map c₁) ≫ G.map (F.map i)
  calc
    c₀ ≫ G.map (F.map i) = i₂ := h₀
    _ = c₂ ≫ G.map i₁ := h₂.symm
    _ = c₂ ≫ (G.map c₁ ≫ G.map (F.map i)) := congrArg (fun q => c₂ ≫ q) hg.symm
    _ = (c₂ ≫ G.map c₁) ≫ G.map (F.map i) := (Category.assoc _ _ _).symm

/-- **The inverse original range comparison has the native inverse composition order.**
For the same actual $F,G,f$, the inverse of the combined range comparison is
$G$ of the inverse comparison for $F$, followed by the inverse comparison for $G$.
The forward coherence and native Iso equality derive this formula.

Fix rings $T,S,R$ and composable $F:\mathsf{Mod}_T^v\to\mathsf{Mod}_S^w$,
$G:\mathsf{Mod}_S^w\to\mathsf{Mod}_R^{w'}$, preserving every cospan limit and span colimit.
For $f:M\to_T N$, set $A_T(f)=\operatorname{range}f$, $Q_T(f)=M/\ker f$, with the native chart.

Source: derived here.
-/
theorem actualArrowRangeExactFunctorIso_composition_inverse
    (f : Arrow (ModuleCat.{v} T)) :
    ((actualArrowRangeExactFunctorIso (F ⋙ G)).app f).inv =
      G.map ((actualArrowRangeExactFunctorIso F).app f).inv ≫
        ((actualArrowRangeExactFunctorIso G).app (F.mapArrow.obj f)).inv := by
  let left := (actualArrowRangeExactFunctorIso (F ⋙ G)).app f
  let right :=
    (actualArrowRangeExactFunctorIso G).app (F.mapArrow.obj f) ≪≫
      G.mapIso ((actualArrowRangeExactFunctorIso F).app f)
  have h : left.hom = right.hom := actualArrowRangeExactFunctorIso_composition F G f
  have he : left = right := Iso.ext h
  simpa only [left, right, Iso.trans_inv, Functor.mapIso_inv] using
    congrArg (fun q => q.inv) he

end ModuleCat
