/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteImageFunctorCompositionPreservation

public import MathlibExt.Algebra.Category.ModuleCat.ArrowExactFunctorRangeComposition
public import MathlibExt.Algebra.Category.ModuleCat.ArrowExactFunctorQuotientComparison

/-!
# Composing original literal-quotient coefficient comparisons

Native finite preservation of composable F and G gives the corresponding
preservation for their composite. Original range-comparison composition
and native chart naturality give the literal quotient-comparison law.
No composite comparison map or desired coherence equation is an input.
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

/-- **The literal quotient comparison is coherent under actual coefficient-functor composition.**
For actual composable $F,G$ between the module categories over $T,S,R$, preserving
their native finite cospan limits and span colimits, the quotient comparison for
$G\circ F$ equals the comparison for $G$ on $Ff$, followed by $G$ of the comparison
for $F$. Composite preservation is earned from F and G; no outcome square is assumed.

Fix rings $T,S,R$ and composable $F:\mathsf{Mod}_T^v\to\mathsf{Mod}_S^w$,
$G:\mathsf{Mod}_S^w\to\mathsf{Mod}_R^{w'}$, preserving every cospan limit and span colimit.
For $f:M\to_T N$, set $A_T(f)=\operatorname{range}f$, $Q_T(f)=M/\ker f$, with the native chart.

Source: derived here.
-/
theorem actualArrowKernelQuotientExactFunctorIso_composition
    (f : Arrow (ModuleCat.{v} T)) :
    ((actualArrowKernelQuotientExactFunctorIso (F ⋙ G)).app f).hom =
      ((actualArrowKernelQuotientExactFunctorIso G).app (F.mapArrow.obj f)).hom ≫
        G.map ((actualArrowKernelQuotientExactFunctorIso F).app f).hom := by
  let c := ((actualArrowKernelQuotientRangeIso T).app f).hom
  let c₁ := ((actualArrowKernelQuotientRangeIso S).app (F.mapArrow.obj f)).hom
  let c₂ := ((actualArrowKernelQuotientRangeIso R).app ((F ⋙ G).mapArrow.obj f)).hom
  let q₀ := ((actualArrowKernelQuotientExactFunctorIso (F ⋙ G)).app f).hom
  let q₁ := ((actualArrowKernelQuotientExactFunctorIso F).app f).hom
  let q₂ := ((actualArrowKernelQuotientExactFunctorIso G).app (F.mapArrow.obj f)).hom
  let r₀ := ((actualArrowRangeExactFunctorIso (F ⋙ G)).app f).hom
  let r₁ := ((actualArrowRangeExactFunctorIso F).app f).hom
  let r₂ := ((actualArrowRangeExactFunctorIso G).app (F.mapArrow.obj f)).hom
  have h₀ : q₀ ≫ G.map (F.map c) = c₂ ≫ r₀ :=
    actualArrowKernelQuotientExactFunctorIso_hom_chart (F ⋙ G) f
  have h₁ : q₁ ≫ F.map c = c₁ ≫ r₁ := actualArrowKernelQuotientExactFunctorIso_hom_chart F f
  have h₂ : q₂ ≫ G.map c₁ = c₂ ≫ r₂ :=
    actualArrowKernelQuotientExactFunctorIso_hom_chart G (F.mapArrow.obj f)
  have hg : G.map q₁ ≫ G.map (F.map c) = G.map c₁ ≫ G.map r₁ :=
    (G.map_comp _ _).symm.trans
      ((congrArg (fun q => G.map q) h₁).trans (G.map_comp _ _))
  have hr : r₀ = r₂ ≫ G.map r₁ := actualArrowRangeExactFunctorIso_composition F G f
  apply (cancel_mono (G.map (F.map c))).1
  change q₀ ≫ G.map (F.map c) = (q₂ ≫ G.map q₁) ≫ G.map (F.map c)
  calc
    q₀ ≫ G.map (F.map c) = c₂ ≫ r₀ := h₀
    _ = c₂ ≫ (r₂ ≫ G.map r₁) := congrArg (fun q => c₂ ≫ q) hr
    _ = (c₂ ≫ r₂) ≫ G.map r₁ := (Category.assoc _ _ _).symm
    _ = (q₂ ≫ G.map c₁) ≫ G.map r₁ := by rw [h₂]
    _ = q₂ ≫ (G.map c₁ ≫ G.map r₁) := Category.assoc _ _ _
    _ = q₂ ≫ (G.map q₁ ≫ G.map (F.map c)) := congrArg (fun q => q₂ ≫ q) hg.symm
    _ = (q₂ ≫ G.map q₁) ≫ G.map (F.map c) := (Category.assoc _ _ _).symm

/-- **The inverse literal quotient comparison has the original reverse composition order.**
For the same actual $F,G,f$, the inverse combined comparison is $G$ of the inverse
comparison for $F$, followed by the inverse comparison for $G$. It is derived
from forward composition and native Iso equality.

Fix rings $T,S,R$ and composable $F:\mathsf{Mod}_T^v\to\mathsf{Mod}_S^w$,
$G:\mathsf{Mod}_S^w\to\mathsf{Mod}_R^{w'}$, preserving every cospan limit and span colimit.
For $f:M\to_T N$, set $A_T(f)=\operatorname{range}f$, $Q_T(f)=M/\ker f$, with the native chart.

Source: derived here.
-/
theorem actualArrowKernelQuotientExactFunctorIso_composition_inverse
    (f : Arrow (ModuleCat.{v} T)) :
    ((actualArrowKernelQuotientExactFunctorIso (F ⋙ G)).app f).inv =
      G.map ((actualArrowKernelQuotientExactFunctorIso F).app f).inv ≫
        ((actualArrowKernelQuotientExactFunctorIso G).app (F.mapArrow.obj f)).inv := by
  let left := (actualArrowKernelQuotientExactFunctorIso (F ⋙ G)).app f
  let right :=
    (actualArrowKernelQuotientExactFunctorIso G).app (F.mapArrow.obj f) ≪≫
      G.mapIso ((actualArrowKernelQuotientExactFunctorIso F).app f)
  have h : left.hom = right.hom := actualArrowKernelQuotientExactFunctorIso_composition F G f
  have he : left = right := Iso.ext h
  simpa only [left, right, Iso.trans_inv, Functor.mapIso_inv] using
    congrArg (fun q => q.inv) he

end ModuleCat
