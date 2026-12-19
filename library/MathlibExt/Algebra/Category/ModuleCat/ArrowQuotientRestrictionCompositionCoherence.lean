/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowRangeRestrictionCompositionCoherence
public import MathlibExt.Algebra.Category.ModuleCat.ArrowQuotientScalarRestriction

/-!
# Composed scalar restriction and the literal kernel quotient

The native combined restriction Iso and its actual arrow Iso already satisfy
the original range-chart composition law. Native first-isomorphism charts
transport that law to the literal quotients by the original kernels.
The proof compares both routes after the native monic chart map.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace ModuleCat

universe u u' u'' v
variable {R : Type u} {S : Type u'} {T : Type u''} [Ring R] [Ring S] [Ring T]
  (σ : R →+* S) (τ : S →+* T)

/-- **The quotient chart for composed restriction agrees with the actual two-step route.**
For arbitrary ring homomorphisms $\sigma:R\to S$, $\tau:S\to T$ and an
actual arrow $f:M\to_T N$, the combined quotient comparison followed by
native restrictScalarsComp equals the quotient-functor image of its native
arrow Iso, then the two successive actual quotient comparisons.
No quotient composition square is supplied as a hypothesis.

Fix rings $R,S,T$, $\sigma:R\to S$, $\tau:S\to T$, and $f:M\to_T N$ in $\mathsf{Mod}_T^v$.
Let $A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$, and $e$ be native restrictScalarsComp.
Its actual arrow isomorphism is $\operatorname{Arrow.isoOfNatIso}(e,f)$.

Source: derived here.
-/
theorem actualArrowKernelQuotientRestrictScalarsIso_composition
    (f : Arrow (ModuleCat.{v} T)) :
    ((actualArrowKernelQuotientRestrictScalarsIso (τ.comp σ)).app f).hom ≫
        ((restrictScalarsComp σ τ).app ((actualArrowKernelQuotientFunctor T).obj f)).hom =
      (actualArrowKernelQuotientFunctor R).map (actualArrowRestrictScalarsCompIso σ τ f).hom ≫
        ((actualArrowKernelQuotientRestrictScalarsIso σ).app
          ((restrictScalars τ).mapArrow.obj f)).hom ≫
        (restrictScalars σ).map ((actualArrowKernelQuotientRestrictScalarsIso τ).app f).hom := by
  let F : ModuleCat.{v} T ⥤ ModuleCat.{v} S := restrictScalars τ
  let G : ModuleCat.{v} S ⥤ ModuleCat.{v} R := restrictScalars σ
  let H : ModuleCat.{v} T ⥤ ModuleCat.{v} R := restrictScalars (τ.comp σ)
  let e : H ≅ F ⋙ G := restrictScalarsComp σ τ
  let a := actualArrowRestrictScalarsCompIso σ τ f
  let c := ((actualArrowKernelQuotientRangeIso T).app f).hom
  let c₁ := ((actualArrowKernelQuotientRangeIso S).app (F.mapArrow.obj f)).hom
  let c₀ := ((actualArrowKernelQuotientRangeIso R).app (H.mapArrow.obj f)).hom
  let c₂ := ((actualArrowKernelQuotientRangeIso R).app ((F ⋙ G).mapArrow.obj f)).hom
  let q₀ := ((actualArrowKernelQuotientRestrictScalarsIso (τ.comp σ)).app f).hom
  let q₁ := ((actualArrowKernelQuotientRestrictScalarsIso τ).app f).hom
  let q₂ := ((actualArrowKernelQuotientRestrictScalarsIso σ).app (F.mapArrow.obj f)).hom
  let r₀ := ((actualArrowRangeRestrictScalarsIso (τ.comp σ)).app f).hom
  let r₁ := ((actualArrowRangeRestrictScalarsIso τ).app f).hom
  let r₂ := ((actualArrowRangeRestrictScalarsIso σ).app (F.mapArrow.obj f)).hom
  let m := (actualArrowKernelQuotientFunctor R).map a.hom
  let n := (actualArrowRangeFunctor R).map a.hom
  have he : (e.app ((actualArrowKernelQuotientFunctor T).obj f)).hom ≫ G.map (F.map c) =
      H.map c ≫ (e.app ((actualArrowRangeFunctor T).obj f)).hom :=
    (e.hom.naturality c).symm
  have h₀ : q₀ ≫ H.map c = c₀ ≫ r₀ :=
    actualArrowKernelQuotientRestrictScalarsIso_hom_chart (τ.comp σ) f
  have h₁ : q₁ ≫ F.map c = c₁ ≫ r₁ :=
    actualArrowKernelQuotientRestrictScalarsIso_hom_chart τ f
  have h₂ : q₂ ≫ G.map c₁ = c₂ ≫ r₂ :=
    actualArrowKernelQuotientRestrictScalarsIso_hom_chart σ (F.mapArrow.obj f)
  have hr : r₀ ≫ (e.app ((actualArrowRangeFunctor T).obj f)).hom = n ≫ r₂ ≫ G.map r₁ :=
    actualArrowRangeRestrictScalarsIso_composition σ τ f
  have hm : m ≫ c₂ = c₀ ≫ n := (actualArrowKernelQuotientRangeIso R).hom.naturality a.hom
  have hg : G.map q₁ ≫ G.map (F.map c) = G.map c₁ ≫ G.map r₁ :=
    (G.map_comp _ _).symm.trans
      ((congrArg (fun t => G.map t) h₁).trans (G.map_comp _ _))
  have hs : (m ≫ q₂ ≫ G.map q₁) ≫ G.map (F.map c) =
      c₀ ≫ (n ≫ r₂ ≫ G.map r₁) := by
    calc
      (m ≫ q₂ ≫ G.map q₁) ≫ G.map (F.map c) =
          m ≫ q₂ ≫ (G.map q₁ ≫ G.map (F.map c)) := by simp only [Category.assoc]
      _ = m ≫ q₂ ≫ (G.map c₁ ≫ G.map r₁) := congrArg (fun t => m ≫ q₂ ≫ t) hg
      _ = m ≫ (q₂ ≫ G.map c₁) ≫ G.map r₁ := by simp only [Category.assoc]
      _ = m ≫ (c₂ ≫ r₂) ≫ G.map r₁ := by rw [h₂]
      _ = (m ≫ c₂) ≫ r₂ ≫ G.map r₁ := by simp only [Category.assoc]
      _ = (c₀ ≫ n) ≫ r₂ ≫ G.map r₁ := by rw [hm]
      _ = c₀ ≫ (n ≫ r₂ ≫ G.map r₁) := by simp only [Category.assoc]
  apply (cancel_mono (G.map (F.map c))).1
  change (q₀ ≫ (e.app ((actualArrowKernelQuotientFunctor T).obj f)).hom) ≫
      G.map (F.map c) = (m ≫ q₂ ≫ G.map q₁) ≫ G.map (F.map c)
  calc
    (q₀ ≫ (e.app ((actualArrowKernelQuotientFunctor T).obj f)).hom) ≫ G.map (F.map c) =
        q₀ ≫ ((e.app ((actualArrowKernelQuotientFunctor T).obj f)).hom ≫
          G.map (F.map c)) := Category.assoc _ _ _
    _ = q₀ ≫ (H.map c ≫ (e.app ((actualArrowRangeFunctor T).obj f)).hom) :=
      congrArg (fun t => q₀ ≫ t) he
    _ = (q₀ ≫ H.map c) ≫ (e.app ((actualArrowRangeFunctor T).obj f)).hom :=
      (Category.assoc _ _ _).symm
    _ = (c₀ ≫ r₀) ≫ (e.app ((actualArrowRangeFunctor T).obj f)).hom := by rw [h₀]
    _ = c₀ ≫ (r₀ ≫ (e.app ((actualArrowRangeFunctor T).obj f)).hom) :=
      Category.assoc _ _ _
    _ = c₀ ≫ (n ≫ r₂ ≫ G.map r₁) := by rw [hr]
    _ = (m ≫ q₂ ≫ G.map q₁) ≫ G.map (F.map c) := hs.symm


/-- **The inverse combined quotient comparison agrees with the inverse two-step route.**
For the same arbitrary $\sigma:R\to S$, $\tau:S\to T$ and actual arrow $f$,
the inverse of the combined comparison followed by native composition is
the inverse of the quotient-functor arrow map and two native restriction legs.
The equation is derived from the forward coherence and native Iso equality.

Fix rings $R,S,T$, $\sigma:R\to S$, $\tau:S\to T$, and $f:M\to_T N$ in $\mathsf{Mod}_T^v$.
Let $A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$, and $e$ be native restrictScalarsComp.
Its actual arrow isomorphism is $\operatorname{Arrow.isoOfNatIso}(e,f)$.

Source: derived here.
-/
theorem actualArrowKernelQuotientRestrictScalarsIso_composition_inverse
    (f : Arrow (ModuleCat.{v} T)) :
    ((restrictScalarsComp σ τ).app ((actualArrowKernelQuotientFunctor T).obj f)).inv ≫
        ((actualArrowKernelQuotientRestrictScalarsIso (τ.comp σ)).app f).inv =
      (restrictScalars σ).map ((actualArrowKernelQuotientRestrictScalarsIso τ).app f).inv ≫
        ((actualArrowKernelQuotientRestrictScalarsIso σ).app
          ((restrictScalars τ).mapArrow.obj f)).inv ≫
        ((actualArrowKernelQuotientFunctor R).mapIso
          (actualArrowRestrictScalarsCompIso σ τ f)).inv := by
  let left :=
    (actualArrowKernelQuotientRestrictScalarsIso (τ.comp σ)).app f ≪≫
      (restrictScalarsComp σ τ).app ((actualArrowKernelQuotientFunctor T).obj f)
  let right :=
    (actualArrowKernelQuotientFunctor R).mapIso (actualArrowRestrictScalarsCompIso σ τ f) ≪≫
      (actualArrowKernelQuotientRestrictScalarsIso σ).app
        ((restrictScalars τ).mapArrow.obj f) ≪≫
          (restrictScalars σ).mapIso ((actualArrowKernelQuotientRestrictScalarsIso τ).app f)
  have h : left.hom = right.hom := actualArrowKernelQuotientRestrictScalarsIso_composition σ τ f
  have he : left = right := Iso.ext h
  have hi := congrArg (fun q => q.inv) he
  simpa only [left, right, Iso.trans_inv, Functor.mapIso_inv, Category.assoc] using hi

end ModuleCat
