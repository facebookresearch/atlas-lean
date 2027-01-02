/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Modules.CechOne
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveEulerAdditivity
public import MathlibExt.AlgebraicGeometry.Modules.FlasqueAcyclic
public import MathlibExt.AlgebraicGeometry.SphericalTwists.AffineVanishing

import MathlibExt.CategoryTheory.Abelian.LeftDerived.LongExact
import MathlibExt.CategoryTheory.Abelian.RightDerived.OpDuality
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

/-!
# Vanishing of second cohomology on a union of two affine open sets

On a scheme over a field that is the union of two affine open sets with affine intersection, the
second cohomology of a quasi-coherent module vanishes. So first cohomology is right exact on short
exact sequences whose first term is quasi-coherent.
-/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe v u

namespace CategoryTheory.Functor.Internal

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A]
  {D : Type*} [Category* D] [Abelian D] (F : A ⥤ D) [F.Additive]

-- If the next derived functor vanishes on the first term, the derived functor maps the second
-- morphism of a short exact sequence to an epimorphism.
private theorem epi_rightDerived_map_of_isZero (S : ShortComplex A) (hS : S.ShortExact) (n : ℕ)
    (h : IsZero ((F.rightDerived (n + 1)).obj S.X₁)) : Epi ((F.rightDerived n).map S.g) := by
  obtain ⟨w, hw⟩ := LeftDerivedDelta.LDexact_A F.op n S.op hS.op
  have h0 : IsZero ((F.op.leftDerived (n + 1)).obj S.op.X₃) :=
    (h.of_iso ((F.rightDerivedOpIso (n + 1)).app S.X₁).symm).op
  have hm : Mono ((F.op.leftDerived n).map S.op.f) := hw.mono_g (h0.eq_zero_of_src _)
  have he : Epi ((F.op.leftDerived n).map S.g.op).unop := by
    have : Mono ((F.op.leftDerived n).map S.g.op) := hm
    infer_instance
  let e := F.rightDerivedOpIso n
  have hn : (F.rightDerived n).map S.g =
      e.hom.app S.X₂ ≫ ((F.op.leftDerived n).map S.g.op).unop ≫ e.inv.app S.X₃ := by
    have := e.hom.naturality S.g
    rw [← cancel_mono (e.hom.app S.X₃), this, Category.assoc, Category.assoc,
      Iso.inv_hom_id_app]
    exact congrArg _ (Category.comp_id _).symm
  rw [hn]
  infer_instance

-- Dimension shifting for vanishing of derived functors.
private theorem isZero_rightDerived_succ_of_shortExact (S : ShortComplex A)
    (hS : S.ShortExact) (n : ℕ)
    (h₂ : IsZero ((F.rightDerived (n + 1)).obj S.X₂))
    (h₃ : IsZero ((F.rightDerived n).obj S.X₃)) : IsZero ((F.rightDerived (n + 1)).obj S.X₁) := by
  obtain ⟨w, hw⟩ := LeftDerivedDelta.LDexact_C F.op n S.op hS.op
  have k₂ : IsZero ((F.op.leftDerived (n + 1)).obj S.op.X₂) :=
    (h₂.of_iso ((F.rightDerivedOpIso (n + 1)).app S.X₂).symm).op
  have k₃ : IsZero ((F.op.leftDerived n).obj S.op.X₁) :=
    (h₃.of_iso ((F.rightDerivedOpIso n).app S.X₃).symm).op
  have h := hw.isZero_of_both_zeros (k₂.eq_zero_of_src _) (k₃.eq_zero_of_tgt _)
  exact h.unop.of_iso ((F.rightDerivedOpIso (n + 1)).app S.X₁)

end CategoryTheory.Functor.Internal

namespace MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus.Internal

open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.MathlibExt.AlgebraicGeometry.SectionExt
open _root_.MathlibExt.AlgebraicGeometry.AffineVanishing
open _root_.MathlibExt.AlgebraicGeometry.FlasqueModules

variable {X : Scheme.{u}}

-- Restriction maps of an injective sheaf of modules are surjective.
private theorem surjective_map_of_injective (I : X.Modules) [Injective I] {U V : X.Opens}
    (h : U ≤ V) :
    Function.Surjective (I.presheaf.map (homOfLE h).op) :=
  flq_of_injective I h

-- Sections over two open sets that agree on the intersection glue.
theorem exists_glue_two (M : X.Modules) {U V : X.Opens} (hUV : U ⊔ V = ⊤) (a : Γ(M, U))
    (b : Γ(M, V)) (h : M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a =
      M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b) :
    ∃ c : Γ(M, ⊤), M.presheaf.map (homOfLE le_top).op c = a ∧
      M.presheaf.map (homOfLE le_top).op c = b := by
  let W : ULift.{u} Bool → X.Opens := fun i ↦ cond i.down U V
  let sf : ∀ i, Γ(M, W i) := fun i ↦
    Bool.rec (motive := fun j ↦ Γ(M, W ⟨j⟩)) b a i.down
  have hc : TopCat.Presheaf.IsCompatible M.presheaf W sf := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩
    · rfl
    · have h' := congrArg (M.presheaf.map (homOfLE (inf_comm V U).le).op) h
      rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp] at h'
      exact h'.symm
    · exact h
    · rfl
  obtain ⟨c, hc⟩ := M.exists_restr_eq W (W := ⊤) (fun _ ↦ le_top)
    (by rw [← hUV]; exact sup_le (le_iSup W ⟨true⟩) (le_iSup W ⟨false⟩)) sf hc
  exact ⟨c, hc ⟨true⟩, hc ⟨false⟩⟩

-- The second cohomology of a quasi-coherent module vanishes on a union of two affine open sets
-- with affine intersection.
private theorem isZero_cohomology_two {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (M : X.Modules)
    (hM : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) M) {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hI : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤) :
    IsZero (cohomology f M 2) := by
  let G := sectionsFunctor f
  have hS := injSC_shortExact M
  let Q := (injSC M).X₃
  have hT := injSC_shortExact Q
  have nat {A B : X.Modules} (φ : A ⟶ B) {W W' : X.Opens} (h : W ≤ W') (t : Γ(A, W')) :
      φ.app W (A.presheaf.map (homOfLE h).op t) = B.presheaf.map (homOfLE h).op (φ.app W' t) :=
    ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) t
  have hvan {W : X.Opens} (hW : IsAffineOpen W) : Van 1 W Q :=
    van_quot hS (van_injective 0 W _) (acy_of_isAffineOpen M hM hW 2 one_le_two)
  have hsurj : Function.Surjective ((injSC Q).g.app ⊤) := by
    intro p
    obtain ⟨a, ha⟩ := surjective_of_van hT (hvan hU) ((injSC Q).X₃.presheaf.map
      (homOfLE (le_top : U ≤ ⊤)).op p)
    obtain ⟨b, hb⟩ := surjective_of_van hT (hvan hV) ((injSC Q).X₃.presheaf.map
      (homOfLE (le_top : V ≤ ⊤)).op p)
    let ρU := (injSC Q).X₂.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op
    let ρV := (injSC Q).X₂.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op
    obtain ⟨q, hq⟩ := Scheme.Modules.exists_app_eq_of_shortExact hT (U ⊓ V) (ρU a - ρV b) (by
      rw [map_sub, nat, nat, ha, hb, ← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply,
        ← Functor.map_comp, ← Functor.map_comp]
      exact sub_self _)
    obtain ⟨i, hi⟩ := surjective_of_van hS (acy_of_isAffineOpen M hM hI 1 le_rfl) q
    obtain ⟨j, hj⟩ := surjective_map_of_injective (injSC M).X₂ (inf_le_left : U ⊓ V ≤ U) i
    obtain ⟨y, hy⟩ : ∃ y : Γ((injSC Q).X₁, U), (injSC Q).X₁.presheaf.map
        (homOfLE (inf_le_left : U ⊓ V ≤ U)).op y = q :=
      ⟨(injSC M).g.app U j, (nat (injSC M).g inf_le_left j).symm.trans
        ((congrArg _ hj).trans hi)⟩
    let a' := a - (injSC Q).f.app U y
    have hz : (injSC Q).g.app U ((injSC Q).f.app U y) = 0 := by
      rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, (injSC Q).zero]
      rfl
    obtain ⟨c, hcU, hcV⟩ := exists_glue_two (injSC Q).X₂ hUV a' b (by
      rw [map_sub, ← nat, hy, hq, sub_sub_cancel])
    refine ⟨c, TopCat.Sheaf.eq_of_locally_eq₂
      (⟨(injSC Q).X₃.presheaf, (injSC Q).X₃.isSheaf⟩ : TopCat.Sheaf Ab.{u} X)
      (homOfLE (le_top : U ≤ ⊤)) (homOfLE (le_top : V ≤ ⊤)) hUV.ge _ _ ?_ ?_⟩
    · refine (nat (injSC Q).g le_top c).symm.trans ?_
      rw [hcU, map_sub, hz, sub_zero, ha]
    · refine (nat (injSC Q).g le_top c).symm.trans ?_
      rw [hcV, hb]
  have h1 : IsZero ((G.rightDerived 1).obj Q) := by
    obtain ⟨e⟩ := G.nonempty_rightDerived_one_equiv_of_isZero _ hT
      (G.isZero_rightDerived_obj_injective_succ 0 (injSC Q).X₂)
    have hr : LinearMap.range (G.map (injSC Q).g).hom = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have : Subsingleton ((G.rightDerived 1).obj Q) := by
      have := Submodule.Quotient.subsingleton_iff.mpr hr
      exact e.injective.subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  exact Functor.Internal.isZero_rightDerived_succ_of_shortExact G _ hS 1
    (G.isZero_rightDerived_obj_injective_succ 1 (injSC M).X₂) h1

-- Let `X` be a scheme over a field that is the union of two affine open sets with affine
-- intersection, and `0 → F₁ → F₂ → F₃ → 0` a short exact sequence of sheaves of modules on `X` with
-- `F₁` quasi-coherent. If `H⁰` and `H¹` of `F₁` and `F₂` and `H⁰` of `F₃` are finite-dimensional,
-- then `h⁰ - h¹` of `F₂` is the sum of those of `F₁` and `F₃`.
theorem finrankEuler01_shortExact_of_isQuasicoherent {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (hM : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) S.X₁) {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hI : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)
    (h₁ : ∀ i ≤ 1, FiniteDimensional k (cohomology f S.X₁ i))
    (h₂ : ∀ i ≤ 1, FiniteDimensional k (cohomology f S.X₂ i))
    (h₃ : FiniteDimensional k (cohomology f S.X₃ 0)) :
    finrankEuler01 f S.X₂ = finrankEuler01 f S.X₁ + finrankEuler01 f S.X₃ :=
  finrankEuler01_shortExact f S hS h₁ h₂ h₃ ((ModuleCat.epi_iff_surjective _).mp
    (Functor.Internal.epi_rightDerived_map_of_isZero (sectionsFunctor f) S hS 1
      (isZero_cohomology_two f S.X₁ hM hU hV hI hUV)))

end MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus.Internal
