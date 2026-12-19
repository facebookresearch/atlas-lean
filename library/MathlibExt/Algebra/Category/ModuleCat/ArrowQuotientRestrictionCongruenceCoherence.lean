/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowRangeRestrictionCongruenceCoherence
public import MathlibExt.Algebra.Category.ModuleCat.ArrowQuotientScalarRestriction

/-!
# Equal scalar restrictions and the literal kernel quotient

Native first-isomorphism chart naturality transports the original range
congruence equation to the literal kernel quotients. The actual ring-map
equality and native restrictScalarsCongr determine both comparison legs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace ModuleCat

universe u u' v
variable {R : Type u} {S : Type u'} [Ring R] [Ring S]
  {σ τ : R →+* S} (h : σ = τ)

/-- **The literal quotient comparison is coherent under equality of the ring map.**
For rings $R,S$, equal homomorphisms $\sigma=\tau:R\to S$, and an actual arrow
$f:M\to_S N$, the quotient map of the native arrow Iso followed by the comparison
for $\tau$ equals the comparison for $\sigma$ followed by native restrictScalarsCongr
on the original quotient. This follows from the actual range equation and charts.

Fix rings $R,S$, homomorphisms $\sigma,\tau:R\to S$, $h:\sigma=\tau$, and
$f:M\to_S N$ in $\mathsf{Mod}_S^v$. Put $A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$.
Let $e$ be native restrictScalarsCongr $h$ and $a=\operatorname{Arrow.isoOfNatIso}(e,f)$.

Source: derived here.
-/
theorem actualArrowKernelQuotientRestrictScalarsIso_congruence
    (f : Arrow (ModuleCat.{v} S)) :
    (actualArrowKernelQuotientFunctor R).map (actualArrowRestrictScalarsCongrIso h f).hom ≫
        ((actualArrowKernelQuotientRestrictScalarsIso τ).app f).hom =
      ((actualArrowKernelQuotientRestrictScalarsIso σ).app f).hom ≫
        ((restrictScalarsCongr h).app ((actualArrowKernelQuotientFunctor S).obj f)).hom := by
  let F : ModuleCat.{v} S ⥤ ModuleCat.{v} R := restrictScalars σ
  let G : ModuleCat.{v} S ⥤ ModuleCat.{v} R := restrictScalars τ
  let e : F ≅ G := restrictScalarsCongr h
  let a := actualArrowRestrictScalarsCongrIso h f
  let c := ((actualArrowKernelQuotientRangeIso S).app f).hom
  let c₀ := ((actualArrowKernelQuotientRangeIso R).app (F.mapArrow.obj f)).hom
  let c₁ := ((actualArrowKernelQuotientRangeIso R).app (G.mapArrow.obj f)).hom
  let q₀ := ((actualArrowKernelQuotientRestrictScalarsIso σ).app f).hom
  let q₁ := ((actualArrowKernelQuotientRestrictScalarsIso τ).app f).hom
  let r₀ := ((actualArrowRangeRestrictScalarsIso σ).app f).hom
  let r₁ := ((actualArrowRangeRestrictScalarsIso τ).app f).hom
  let m := (actualArrowKernelQuotientFunctor R).map a.hom
  let n := (actualArrowRangeFunctor R).map a.hom
  let b := (e.app ((actualArrowKernelQuotientFunctor S).obj f)).hom
  let d := (e.app ((actualArrowRangeFunctor S).obj f)).hom
  have h₀ : q₀ ≫ F.map c = c₀ ≫ r₀ := actualArrowKernelQuotientRestrictScalarsIso_hom_chart σ f
  have h₁ : q₁ ≫ G.map c = c₁ ≫ r₁ := actualArrowKernelQuotientRestrictScalarsIso_hom_chart τ f
  have hn : m ≫ c₁ = c₀ ≫ n := (actualArrowKernelQuotientRangeIso R).hom.naturality a.hom
  have hr : n ≫ r₁ = r₀ ≫ d := actualArrowRangeRestrictScalarsIso_congruence h f
  have he : F.map c ≫ d = b ≫ G.map c := e.hom.naturality c
  apply (cancel_mono (G.map c)).1
  change (m ≫ q₁) ≫ G.map c = (q₀ ≫ b) ≫ G.map c
  calc
    (m ≫ q₁) ≫ G.map c = m ≫ (c₁ ≫ r₁) := by rw [Category.assoc, h₁]
    _ = (m ≫ c₁) ≫ r₁ := (Category.assoc _ _ _).symm
    _ = (c₀ ≫ n) ≫ r₁ := by rw [hn]
    _ = c₀ ≫ (n ≫ r₁) := Category.assoc _ _ _
    _ = c₀ ≫ (r₀ ≫ d) := congrArg (fun t => c₀ ≫ t) hr
    _ = (c₀ ≫ r₀) ≫ d := (Category.assoc _ _ _).symm
    _ = (q₀ ≫ F.map c) ≫ d := by rw [h₀]
    _ = q₀ ≫ (F.map c ≫ d) := Category.assoc _ _ _
    _ = q₀ ≫ (b ≫ G.map c) := congrArg (fun t => q₀ ≫ t) he
    _ = (q₀ ≫ b) ≫ G.map c := (Category.assoc _ _ _).symm

/-- **The inverse quotient comparison has the same actual equality-of-restriction square.**
For the same $\sigma,\tau,h,f$, native restrictScalarsCongr on the original quotient
followed by the inverse comparison for $\tau$ equals the inverse comparison for
$\sigma$ followed by the quotient map of the native arrow Iso.

Fix rings $R,S$, homomorphisms $\sigma,\tau:R\to S$, $h:\sigma=\tau$, and
$f:M\to_S N$ in $\mathsf{Mod}_S^v$. Put $A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$.
Let $e$ be native restrictScalarsCongr $h$ and $a=\operatorname{Arrow.isoOfNatIso}(e,f)$.

Source: derived here.
-/
theorem actualArrowKernelQuotientRestrictScalarsIso_congruence_inverse
    (f : Arrow (ModuleCat.{v} S)) :
    ((restrictScalarsCongr h).app ((actualArrowKernelQuotientFunctor S).obj f)).hom ≫
        ((actualArrowKernelQuotientRestrictScalarsIso τ).app f).inv =
      ((actualArrowKernelQuotientRestrictScalarsIso σ).app f).inv ≫
        (actualArrowKernelQuotientFunctor R).map (actualArrowRestrictScalarsCongrIso h f).hom :=
  by
    let e₀ := (actualArrowKernelQuotientRestrictScalarsIso σ).app f
    let e₁ := (actualArrowKernelQuotientRestrictScalarsIso τ).app f
    let a := (actualArrowKernelQuotientFunctor R).map (actualArrowRestrictScalarsCongrIso h f).hom
    let b := ((restrictScalarsCongr h).app ((actualArrowKernelQuotientFunctor S).obj f)).hom
    have hw : a ≫ e₁.hom = e₀.hom ≫ b :=
      actualArrowKernelQuotientRestrictScalarsIso_congruence h f
    apply (cancel_epi e₀.hom).1
    change e₀.hom ≫ (b ≫ e₁.inv) = e₀.hom ≫ (e₀.inv ≫ a)
    calc
      e₀.hom ≫ (b ≫ e₁.inv) = (e₀.hom ≫ b) ≫ e₁.inv := (Category.assoc _ _ _).symm
      _ = (a ≫ e₁.hom) ≫ e₁.inv := congrArg (fun t => t ≫ e₁.inv) hw.symm
      _ = a := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = e₀.hom ≫ (e₀.inv ≫ a) := by rw [Iso.hom_inv_id_assoc]

end ModuleCat
