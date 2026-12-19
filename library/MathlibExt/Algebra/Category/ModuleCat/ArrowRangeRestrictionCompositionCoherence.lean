/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowRangeScalarRestriction

/-!
# Composition of native scalar restriction and original range charts

For arbitrary ring homomorphisms σ : R → S and τ : S → T, native
restriction by τ ∘ σ is naturally isomorphic to successive restriction.
Native Arrow.isoOfNatIso gives the actual comparison of the restricted arrows.

The original-range comparison for τ ∘ σ agrees with the two successive
original-range comparisons after this native arrow Iso. The proof uses
the actual original monic range inclusion and native composition naturality.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace ModuleCat

universe u u' u'' v
variable {R : Type u} {S : Type u'} {T : Type u''} [Ring R] [Ring S] [Ring T]
  (σ : R →+* S) (τ : S →+* T)

/-- **The comparison of composed restricted arrows is native.**
Let $\sigma:R\to S$, $\tau:S\to T$ be homomorphisms of arbitrary rings,
and $f:M\to_T N$ an actual arrow in $\operatorname{ModuleCat}_T^v$.
Use native restrictScalarsComp and Arrow.isoOfNatIso to compare restriction
by $\tau\circ\sigma$ with the two successive restrictions of this original arrow.

Fix rings $R,S,T$, $\sigma:R\to S$, $\tau:S\to T$, and $f:M\to_T N$ in $\mathsf{Mod}_T^v$.
Let $A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$, and $e$ be native restrictScalarsComp.
Its actual arrow isomorphism is $\operatorname{Arrow.isoOfNatIso}(e,f)$.

Source: derived here.
-/
def actualArrowRestrictScalarsCompIso (f : Arrow (ModuleCat.{v} T)) :
    (restrictScalars (τ.comp σ)).mapArrow.obj f ≅
      (restrictScalars τ ⋙ restrictScalars σ).mapArrow.obj f :=
  Arrow.isoOfNatIso (restrictScalarsComp σ τ) f

/-- **The range chart for composed restriction agrees with the actual two-step route.**
For $R,S,T,\sigma,\tau,f$ as above, follow the combined range comparison by
native restrictScalarsComp on the original range. This equals the range-functor
image of the native arrow comparison, the range comparison for $\sigma$,
and restriction by $\sigma$ of the range comparison for $\tau$.
No composition square is supplied as an assumption.

Fix rings $R,S,T$, $\sigma:R\to S$, $\tau:S\to T$, and $f:M\to_T N$ in $\mathsf{Mod}_T^v$.
Let $A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$, and $e$ be native restrictScalarsComp.
Its actual arrow isomorphism is $\operatorname{Arrow.isoOfNatIso}(e,f)$.

Source: derived here.
-/
theorem actualArrowRangeRestrictScalarsIso_composition
    (f : Arrow (ModuleCat.{v} T)) :
    ((actualArrowRangeRestrictScalarsIso (τ.comp σ)).app f).hom ≫
        ((restrictScalarsComp σ τ).app ((actualArrowRangeFunctor T).obj f)).hom =
      (actualArrowRangeFunctor R).map (actualArrowRestrictScalarsCompIso σ τ f).hom ≫
        ((actualArrowRangeRestrictScalarsIso σ).app ((restrictScalars τ).mapArrow.obj f)).hom ≫
        (restrictScalars σ).map ((actualArrowRangeRestrictScalarsIso τ).app f).hom := by
  let F : ModuleCat.{v} T ⥤ ModuleCat.{v} S := restrictScalars τ
  let G : ModuleCat.{v} S ⥤ ModuleCat.{v} R := restrictScalars σ
  let H : ModuleCat.{v} T ⥤ ModuleCat.{v} R := restrictScalars (τ.comp σ)
  let e : H ≅ F ⋙ G := restrictScalarsComp σ τ
  let a := actualArrowRestrictScalarsCompIso σ τ f
  let i := (actualArrowRangeInclusion T).app f
  let i₁ := (actualArrowRangeInclusion S).app (F.mapArrow.obj f)
  let i₂ := (actualArrowRangeInclusion R).app ((F ⋙ G).mapArrow.obj f)
  let i₀ := (actualArrowRangeInclusion R).app (H.mapArrow.obj f)
  let c₀ := ((actualArrowRangeRestrictScalarsIso (τ.comp σ)).app f).hom
  let c₁ := ((actualArrowRangeRestrictScalarsIso τ).app f).hom
  let c₂ := ((actualArrowRangeRestrictScalarsIso σ).app (F.mapArrow.obj f)).hom
  let m := (actualArrowRangeFunctor R).map a.hom
  have he : H.map i ≫ (e.app f.right).hom =
      (e.app ((actualArrowRangeFunctor T).obj f)).hom ≫ G.map (F.map i) :=
    e.hom.naturality i
  have h₀ : c₀ ≫ H.map i = i₀ :=
    actualArrowRangeRestrictScalarsIsoApp_hom_inclusion (τ.comp σ) f
  have h₁ : c₁ ≫ F.map i = i₁ :=
    actualArrowRangeRestrictScalarsIsoApp_hom_inclusion τ f
  have h₂ : c₂ ≫ G.map i₁ = i₂ :=
    actualArrowRangeRestrictScalarsIsoApp_hom_inclusion σ (F.mapArrow.obj f)
  have hm : m ≫ i₂ = i₀ ≫ (e.app f.right).hom :=
    (actualArrowRangeInclusion R).naturality a.hom
  have hg : G.map c₁ ≫ G.map (F.map i) = G.map i₁ :=
    (G.map_comp _ _).symm.trans (congrArg (fun q => G.map q) h₁)
  apply (cancel_mono (G.map (F.map i))).1
  change (c₀ ≫ (e.app ((actualArrowRangeFunctor T).obj f)).hom) ≫ G.map (F.map i) =
    (m ≫ c₂ ≫ G.map c₁) ≫ G.map (F.map i)
  calc
    (c₀ ≫ (e.app ((actualArrowRangeFunctor T).obj f)).hom) ≫ G.map (F.map i) =
        c₀ ≫ ((e.app ((actualArrowRangeFunctor T).obj f)).hom ≫ G.map (F.map i)) :=
      Category.assoc _ _ _
    _ = c₀ ≫ (H.map i ≫ (e.app f.right).hom) := congrArg (fun q => c₀ ≫ q) he.symm
    _ = (c₀ ≫ H.map i) ≫ (e.app f.right).hom := (Category.assoc _ _ _).symm
    _ = i₀ ≫ (e.app f.right).hom := by rw [h₀]
    _ = m ≫ i₂ := hm.symm
    _ = m ≫ (c₂ ≫ G.map i₁) := congrArg (fun q => m ≫ q) h₂.symm
    _ = m ≫ (c₂ ≫ (G.map c₁ ≫ G.map (F.map i))) :=
      congrArg (fun q => m ≫ (c₂ ≫ q)) hg.symm
    _ = (m ≫ c₂ ≫ G.map c₁) ≫ G.map (F.map i) := by
      simp only [Category.assoc]

/-- **The inverse combined range comparison is fixed by the actual two-step comparison.**
The combined comparison composed with native restrictScalarsComp is an
isomorphism. Its inverse is the inverse of the actual range/arrow two-step route,
so no separate inverse coefficient comparison is assumed.

Fix rings $R,S,T$, $\sigma:R\to S$, $\tau:S\to T$, and $f:M\to_T N$ in $\mathsf{Mod}_T^v$.
Let $A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$, and $e$ be native restrictScalarsComp.
Its actual arrow isomorphism is $\operatorname{Arrow.isoOfNatIso}(e,f)$.

Source: derived here.
-/
theorem actualArrowRangeRestrictScalarsIso_composition_inverse
    (f : Arrow (ModuleCat.{v} T)) :
    ((restrictScalarsComp σ τ).app ((actualArrowRangeFunctor T).obj f)).inv ≫
        ((actualArrowRangeRestrictScalarsIso (τ.comp σ)).app f).inv =
      (restrictScalars σ).map ((actualArrowRangeRestrictScalarsIso τ).app f).inv ≫
        ((actualArrowRangeRestrictScalarsIso σ).app ((restrictScalars τ).mapArrow.obj f)).inv ≫
        ((actualArrowRangeFunctor R).mapIso
          (actualArrowRestrictScalarsCompIso σ τ f)).inv := by
  let left :=
    (actualArrowRangeRestrictScalarsIso (τ.comp σ)).app f ≪≫
      (restrictScalarsComp σ τ).app ((actualArrowRangeFunctor T).obj f)
  let right :=
    (actualArrowRangeFunctor R).mapIso (actualArrowRestrictScalarsCompIso σ τ f) ≪≫
      (actualArrowRangeRestrictScalarsIso σ).app ((restrictScalars τ).mapArrow.obj f) ≪≫
        (restrictScalars σ).mapIso ((actualArrowRangeRestrictScalarsIso τ).app f)
  have h : left.hom = right.hom := actualArrowRangeRestrictScalarsIso_composition σ τ f
  have he : left = right := Iso.ext h
  have hi := congrArg (fun q => q.inv) he
  simpa only [left, right, Iso.trans_inv, Functor.mapIso_inv, Category.assoc] using hi

end ModuleCat
