/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowRangeScalarRestriction

/-!
# Equal scalar restrictions and original range comparison maps

Native restrictScalarsCongr gives the comparison of restrictions along equal
ring homomorphisms, and native Arrow.isoOfNatIso gives the corresponding
actual arrow comparison. Original range inclusion characteristics prove
coherence of the earned range maps with those native comparisons.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace ModuleCat

universe u u' v
variable {R : Type u} {S : Type u'} [Ring R] [Ring S]
  {σ τ : R →+* S} (h : σ = τ)

/-- **The comparison of equal restricted arrows is native.**
For rings $R,S$, equal homomorphisms $\sigma=\tau:R\to S$, and an actual
arrow $f:M\to_S N$, native restrictScalarsCongr and Arrow.isoOfNatIso give
the actual arrow Iso between the two scalar restrictions.

Fix rings $R,S$, homomorphisms $\sigma,\tau:R\to S$, $h:\sigma=\tau$, and
$f:M\to_S N$ in $\mathsf{Mod}_S^v$. Put $A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$.
Let $e$ be native restrictScalarsCongr $h$ and $a=\operatorname{Arrow.isoOfNatIso}(e,f)$.

Source: derived here.
-/
def actualArrowRestrictScalarsCongrIso (f : Arrow (ModuleCat.{v} S)) :
    (restrictScalars σ).mapArrow.obj f ≅ (restrictScalars τ).mapArrow.obj f :=
  Arrow.isoOfNatIso (restrictScalarsCongr h) f

/-- **The earned range comparison is coherent under equality of the ring map.**
For the same $R,S,\sigma,\tau,h,f$, the actual range map of the native arrow
comparison followed by the range comparison for $\tau$ equals the range
comparison for $\sigma$ followed by native restrictScalarsCongr on the
original range object. The original maps determine this square.

Fix rings $R,S$, homomorphisms $\sigma,\tau:R\to S$, $h:\sigma=\tau$, and
$f:M\to_S N$ in $\mathsf{Mod}_S^v$. Put $A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$.
Let $e$ be native restrictScalarsCongr $h$ and $a=\operatorname{Arrow.isoOfNatIso}(e,f)$.

Source: derived here.
-/
theorem actualArrowRangeRestrictScalarsIso_congruence
    (f : Arrow (ModuleCat.{v} S)) :
    (actualArrowRangeFunctor R).map (actualArrowRestrictScalarsCongrIso h f).hom ≫
        ((actualArrowRangeRestrictScalarsIso τ).app f).hom =
      ((actualArrowRangeRestrictScalarsIso σ).app f).hom ≫
        ((restrictScalarsCongr h).app ((actualArrowRangeFunctor S).obj f)).hom := by
  let F : ModuleCat.{v} S ⥤ ModuleCat.{v} R := restrictScalars σ
  let G : ModuleCat.{v} S ⥤ ModuleCat.{v} R := restrictScalars τ
  let e : F ≅ G := restrictScalarsCongr h
  let a := actualArrowRestrictScalarsCongrIso h f
  let i := (actualArrowRangeInclusion S).app f
  let i₀ := (actualArrowRangeInclusion R).app (F.mapArrow.obj f)
  let i₁ := (actualArrowRangeInclusion R).app (G.mapArrow.obj f)
  let c₀ := ((actualArrowRangeRestrictScalarsIso σ).app f).hom
  let c₁ := ((actualArrowRangeRestrictScalarsIso τ).app f).hom
  let m := (actualArrowRangeFunctor R).map a.hom
  have hc₀ : c₀ ≫ F.map i = i₀ := actualArrowRangeRestrictScalarsIsoApp_hom_inclusion σ f
  have hc₁ : c₁ ≫ G.map i = i₁ := actualArrowRangeRestrictScalarsIsoApp_hom_inclusion τ f
  have hm : m ≫ i₁ = i₀ ≫ (e.app f.right).hom :=
    (actualArrowRangeInclusion R).naturality a.hom
  have he : F.map i ≫ (e.app f.right).hom =
      (e.app ((actualArrowRangeFunctor S).obj f)).hom ≫ G.map i :=
    e.hom.naturality i
  apply (cancel_mono (G.map i)).1
  change (m ≫ c₁) ≫ G.map i =
    (c₀ ≫ (e.app ((actualArrowRangeFunctor S).obj f)).hom) ≫ G.map i
  calc
    (m ≫ c₁) ≫ G.map i = m ≫ i₁ := by rw [Category.assoc, hc₁]
    _ = i₀ ≫ (e.app f.right).hom := hm
    _ = (c₀ ≫ F.map i) ≫ (e.app f.right).hom := by rw [hc₀]
    _ = c₀ ≫ (F.map i ≫ (e.app f.right).hom) := Category.assoc _ _ _
    _ = c₀ ≫ ((e.app ((actualArrowRangeFunctor S).obj f)).hom ≫ G.map i) :=
      congrArg (fun q => c₀ ≫ q) he
    _ = (c₀ ≫ (e.app ((actualArrowRangeFunctor S).obj f)).hom) ≫ G.map i :=
      (Category.assoc _ _ _).symm

/-- **The inverse range comparison obeys the same equality-of-restriction square.**
For the same actual data, native restrictScalarsCongr followed by the inverse
comparison for $\tau$ equals the inverse comparison for $\sigma$ followed by
the actual range map of the native arrow Iso.

Fix rings $R,S$, homomorphisms $\sigma,\tau:R\to S$, $h:\sigma=\tau$, and
$f:M\to_S N$ in $\mathsf{Mod}_S^v$. Put $A(f)=\operatorname{range}f$, $Q(f)=M/\ker f$.
Let $e$ be native restrictScalarsCongr $h$ and $a=\operatorname{Arrow.isoOfNatIso}(e,f)$.

Source: derived here.
-/
theorem actualArrowRangeRestrictScalarsIso_congruence_inverse
    (f : Arrow (ModuleCat.{v} S)) :
    ((restrictScalarsCongr h).app ((actualArrowRangeFunctor S).obj f)).hom ≫
        ((actualArrowRangeRestrictScalarsIso τ).app f).inv =
      ((actualArrowRangeRestrictScalarsIso σ).app f).inv ≫
        (actualArrowRangeFunctor R).map (actualArrowRestrictScalarsCongrIso h f).hom := by
  let e₀ := (actualArrowRangeRestrictScalarsIso σ).app f
  let e₁ := (actualArrowRangeRestrictScalarsIso τ).app f
  let a := (actualArrowRangeFunctor R).map (actualArrowRestrictScalarsCongrIso h f).hom
  let b := ((restrictScalarsCongr h).app ((actualArrowRangeFunctor S).obj f)).hom
  have hw : a ≫ e₁.hom = e₀.hom ≫ b := actualArrowRangeRestrictScalarsIso_congruence h f
  apply (cancel_epi e₀.hom).1
  change e₀.hom ≫ (b ≫ e₁.inv) = e₀.hom ≫ (e₀.inv ≫ a)
  calc
    e₀.hom ≫ (b ≫ e₁.inv) = (e₀.hom ≫ b) ≫ e₁.inv := (Category.assoc _ _ _).symm
    _ = (a ≫ e₁.hom) ≫ e₁.inv := congrArg (fun q => q ≫ e₁.inv) hw.symm
    _ = a := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = e₀.hom ≫ (e₀.inv ≫ a) := by rw [Iso.hom_inv_id_assoc]

end ModuleCat
