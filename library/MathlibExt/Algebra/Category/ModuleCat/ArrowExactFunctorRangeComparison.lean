/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowRangeInclusion
public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images

/-!
# Actual range comparisons for image-preserving module coefficient functors

A module coefficient functor that preserves the native finite cospan limits
and span colimits earns an image comparison Iso. Native image/range charts
identify the literal original range models. Their subtype characteristics
give the actual arrow naturality and coefficient-natural-Iso coherence.

These finite preservation hypotheses are structural. No range comparison
or desired comparison square is assumed.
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

/-- **Finite image preservation earns the literal original range comparison.**
For rings $S,R$, an actual $F:\operatorname{ModuleCat}_S^v\to\operatorname{ModuleCat}_R^w$
preserving finite cospan limits and span colimits, and an original arrow $f:M\to_S N$,
native image preservation and native image/range charts give
$\operatorname{range}(Ff)\simeq_R F(\operatorname{range}f)$.
Scalar and source/target carrier universes are independent.

Fix rings $S,R$ and $F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan
limit and span colimit. For $f:M\to_S N$, set $A_S(f)=\operatorname{range}f$,
$Q_S(f)=M/\ker f$, with native inclusion $i_f:A_S(f)\to N$ and chart $c_f:Q_S(f)\simeq A_S(f)$.

Source: derived here.
-/
def actualArrowRangeExactFunctorIsoApp (f : Arrow (ModuleCat.{v} S)) :
    (actualArrowRangeFunctor R).obj (F.mapArrow.obj f) ≅
      F.obj ((actualArrowRangeFunctor S).obj f) :=
  (ModuleCat.imageIsoRange (F.map f.hom)).symm ≪≫
    PreservesImage.iso F f.hom ≪≫ F.mapIso (ModuleCat.imageIsoRange f.hom)

/-- **The earned range comparison retains the original subtype inclusion.**
With $R,S,F,f$ and the finite preservation hypotheses above, the actual
comparison followed by $F$ of the original range inclusion equals the original
range inclusion of $Ff$. This is a native image-comparison characteristic.

Fix rings $S,R$ and $F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan
limit and span colimit. For $f:M\to_S N$, set $A_S(f)=\operatorname{range}f$,
$Q_S(f)=M/\ker f$, with native inclusion $i_f:A_S(f)\to N$ and chart $c_f:Q_S(f)\simeq A_S(f)$.

Source: derived here.
-/
@[reassoc]
theorem actualArrowRangeExactFunctorIsoApp_hom_inclusion
    (f : Arrow (ModuleCat.{v} S)) :
    (actualArrowRangeExactFunctorIsoApp F f).hom ≫
        F.map ((actualArrowRangeInclusion S).app f) =
      (actualArrowRangeInclusion R).app (F.mapArrow.obj f) := by
  dsimp [actualArrowRangeExactFunctorIsoApp, actualArrowRangeInclusion]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Functor.map_comp,
    ModuleCat.imageIsoRange_hom_subtype, PreservesImage.hom_comp_map_image_ι,
    ModuleCat.imageIsoRange_inv_image_ι]

/-- **Actual arrow naturality is derived from the original inclusion characteristic.**
For $\alpha:f\to g$ over $S$, the range transport for $F\alpha$ followed by the
comparison at $g$ equals the comparison at $f$ followed by $F$ of the original
range transport. The finite preservation hypotheses remain explicit.

Fix rings $S,R$ and $F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan
limit and span colimit. For $f:M\to_S N$, set $A_S(f)=\operatorname{range}f$,
$Q_S(f)=M/\ker f$, with native inclusion $i_f:A_S(f)\to N$ and chart $c_f:Q_S(f)\simeq A_S(f)$.

Source: derived here.
-/
theorem actualArrowRangeExactFunctorIsoApp_naturality
    {f g : Arrow (ModuleCat.{v} S)} (α : f ⟶ g) :
    (actualArrowRangeFunctor R).map (F.mapArrow.map α) ≫
        (actualArrowRangeExactFunctorIsoApp F g).hom =
      (actualArrowRangeExactFunctorIsoApp F f).hom ≫
        F.map ((actualArrowRangeFunctor S).map α) := by
  let i₀ := (actualArrowRangeInclusion S).app f
  let i₁ := (actualArrowRangeInclusion S).app g
  let j₀ := (actualArrowRangeInclusion R).app (F.mapArrow.obj f)
  let j₁ := (actualArrowRangeInclusion R).app (F.mapArrow.obj g)
  let e₀ := (actualArrowRangeExactFunctorIsoApp F f).hom
  let e₁ := (actualArrowRangeExactFunctorIsoApp F g).hom
  let a := (actualArrowRangeFunctor R).map (F.mapArrow.map α)
  have h₀ : e₀ ≫ F.map i₀ = j₀ := actualArrowRangeExactFunctorIsoApp_hom_inclusion F f
  have h₁ : e₁ ≫ F.map i₁ = j₁ := actualArrowRangeExactFunctorIsoApp_hom_inclusion F g
  have hs : (actualArrowRangeFunctor S).map α ≫ i₁ = i₀ ≫ α.right :=
    (actualArrowRangeInclusion S).naturality α
  have hf : F.map ((actualArrowRangeFunctor S).map α) ≫ F.map i₁ =
      F.map i₀ ≫ F.map α.right :=
    (F.map_comp _ _).symm.trans
      ((congrArg (fun q => F.map q) hs).trans (F.map_comp _ _))
  letI : Mono (F.map i₁) := preserves_mono_of_preservesLimit F i₁
  apply (cancel_mono (F.map i₁)).1
  change (a ≫ e₁) ≫ F.map i₁ =
    (e₀ ≫ F.map ((actualArrowRangeFunctor S).map α)) ≫ F.map i₁
  calc
    (a ≫ e₁) ≫ F.map i₁ = a ≫ j₁ := by rw [Category.assoc, h₁]
    _ = j₀ ≫ F.map α.right := (actualArrowRangeInclusion R).naturality (F.mapArrow.map α)
    _ = (e₀ ≫ F.map i₀) ≫ F.map α.right := by rw [h₀]
    _ = e₀ ≫ (F.map i₀ ≫ F.map α.right) := Category.assoc _ _ _
    _ = e₀ ≫ (F.map ((actualArrowRangeFunctor S).map α) ≫ F.map i₁) :=
      congrArg (fun q => e₀ ≫ q) hf.symm
    _ = (e₀ ≫ F.map ((actualArrowRangeFunctor S).map α)) ≫ F.map i₁ :=
      (Category.assoc _ _ _).symm

/-- **Finite image preservation gives a natural Iso of the literal range functors.**
For the actual $F$ above, the native original-range comparisons identify
$\operatorname{range}_R\circ F.mapArrow$ with $F\circ\operatorname{range}_S$,
retaining all finite preservation hypotheses and independent carrier universes.

Fix rings $S,R$ and $F:\mathsf{Mod}_S^v\to\mathsf{Mod}_R^w$ preserving every cospan
limit and span colimit. For $f:M\to_S N$, set $A_S(f)=\operatorname{range}f$,
$Q_S(f)=M/\ker f$, with native inclusion $i_f:A_S(f)\to N$ and chart $c_f:Q_S(f)\simeq A_S(f)$.

Source: derived here.
-/
def actualArrowRangeExactFunctorIso :
    F.mapArrow ⋙ actualArrowRangeFunctor R ≅ actualArrowRangeFunctor S ⋙ F :=
  NatIso.ofComponents (actualArrowRangeExactFunctorIsoApp F) (by
    intro f g α
    exact actualArrowRangeExactFunctorIsoApp_naturality F α)

end ModuleCat
