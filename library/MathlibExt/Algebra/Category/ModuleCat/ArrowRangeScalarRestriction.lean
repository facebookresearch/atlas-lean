/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowRangeInclusion
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images

/-!
# Native original-range models under scalar restriction

An arbitrary ring homomorphism σ : R → S gives the native scalar-restriction
functor F : ModuleCat S → ModuleCat R. Native finite limit and colimit
preservation earns its image comparison Iso. Composing this with the native
image/range charts identifies range(F f) with F(range f).

The comparison is characterized by the original subtype maps, and these
characteristics prove its naturality on actual module-arrow squares.
No flatness or invertibility of σ, or expected range Iso, is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u u' v

variable {R : Type u} {S : Type u'} [Ring R] [Ring S] (σ : R →+* S)

/-- **Scalar restriction earns the original range-model Iso from native image preservation.**
Let $R,S$ be arbitrary rings, $\sigma:R\to S$ a ring homomorphism, and
$f:M\to_S N$ an actual arrow in $\operatorname{ModuleCat}_S^v$.
The native $F=\operatorname{restrictScalars}\sigma$ gives
$\operatorname{range}(Ff)\simeq_R F(\operatorname{range}f)$ by its actual
image comparison and the native image/range charts. Ring universes are independent.

Source: derived here.
-/
def actualArrowRangeRestrictScalarsIsoApp (f : Arrow (ModuleCat.{v} S)) :
    (actualArrowRangeFunctor R).obj ((restrictScalars σ).mapArrow.obj f) ≅
      (restrictScalars σ).obj ((actualArrowRangeFunctor S).obj f) := by
  let F : ModuleCat.{v} S ⥤ ModuleCat.{v} R := restrictScalars σ
  exact (ModuleCat.imageIsoRange (F.map f.hom)).symm ≪≫
    PreservesImage.iso F f.hom ≪≫ F.mapIso (ModuleCat.imageIsoRange f.hom)

/-- **The actual scalar-restriction comparison preserves the original subtype map.**
For $R,S,\sigma,f,F$ as above, the range comparison followed by $F$ of the
original range inclusion equals the original range inclusion of $Ff$.
This characteristic uses native image/range and image-preservation equations.

Source: derived here.
-/
@[reassoc]
theorem actualArrowRangeRestrictScalarsIsoApp_hom_inclusion
    (f : Arrow (ModuleCat.{v} S)) :
    (actualArrowRangeRestrictScalarsIsoApp σ f).hom ≫
        (restrictScalars σ).map ((actualArrowRangeInclusion S).app f) =
      (actualArrowRangeInclusion R).app ((restrictScalars σ).mapArrow.obj f) := by
  dsimp [actualArrowRangeRestrictScalarsIsoApp, actualArrowRangeInclusion]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Functor.map_comp,
    ModuleCat.imageIsoRange_hom_subtype, PreservesImage.hom_comp_map_image_ι,
    ModuleCat.imageIsoRange_inv_image_ι]

/-- **The original range-model Iso is natural under every actual arrow square.**
For $\alpha:f\to g$ over $S$, native scalar restriction and the two literal
range functors give the commuting comparison square. The proof cancels the
native monic range inclusion and uses the actual original subtype characteristics.

Source: derived here.
-/
theorem actualArrowRangeRestrictScalarsIsoApp_naturality
    {f g : Arrow (ModuleCat.{v} S)} (α : f ⟶ g) :
    (actualArrowRangeFunctor R).map ((restrictScalars σ).mapArrow.map α) ≫
        (actualArrowRangeRestrictScalarsIsoApp σ g).hom =
      (actualArrowRangeRestrictScalarsIsoApp σ f).hom ≫
        (restrictScalars σ).map ((actualArrowRangeFunctor S).map α) := by
  let F : ModuleCat.{v} S ⥤ ModuleCat.{v} R := restrictScalars σ
  let a := (actualArrowRangeFunctor R).map (F.mapArrow.map α)
  let e₀ := (actualArrowRangeRestrictScalarsIsoApp σ f).hom
  let e₁ := (actualArrowRangeRestrictScalarsIsoApp σ g).hom
  let i₀ := (actualArrowRangeInclusion S).app f
  let i₁ := (actualArrowRangeInclusion S).app g
  let j₀ := (actualArrowRangeInclusion R).app (F.mapArrow.obj f)
  let j₁ := (actualArrowRangeInclusion R).app (F.mapArrow.obj g)
  have h₀ : e₀ ≫ F.map i₀ = j₀ := actualArrowRangeRestrictScalarsIsoApp_hom_inclusion σ f
  have h₁ : e₁ ≫ F.map i₁ = j₁ := actualArrowRangeRestrictScalarsIsoApp_hom_inclusion σ g
  have hs : (actualArrowRangeFunctor S).map α ≫ i₁ = i₀ ≫ α.right :=
    (actualArrowRangeInclusion S).naturality α
  have hf : F.map ((actualArrowRangeFunctor S).map α) ≫ F.map i₁ =
      F.map i₀ ≫ F.map α.right := by
    exact (F.map_comp _ _).symm.trans
      ((congrArg (fun q => F.map q) hs).trans (F.map_comp _ _))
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

/-- **The original range comparison is a natural Iso for arbitrary scalar restriction.**
For $F=\operatorname{restrictScalars}\sigma$, the natural Iso identifies
$\operatorname{range}_R\circ F.mapArrow$ with
$F\circ\operatorname{range}_S$.
Every component is the earned native comparison above; no comparison input is supplied.

Source: derived here.
-/
def actualArrowRangeRestrictScalarsIso :
    (restrictScalars σ : ModuleCat.{v} S ⥤ ModuleCat.{v} R).mapArrow ⋙
      actualArrowRangeFunctor R ≅
      actualArrowRangeFunctor S ⋙ restrictScalars σ :=
  NatIso.ofComponents (actualArrowRangeRestrictScalarsIsoApp σ) (by
    intro f g α
    exact actualArrowRangeRestrictScalarsIsoApp_naturality σ α)

end ModuleCat
