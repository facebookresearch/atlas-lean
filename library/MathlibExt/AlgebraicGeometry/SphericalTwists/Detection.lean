/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.SectionExt
public import MathlibExt.Algebra.Homology.DerivedCategory.AdaptedClass

/-!
# Detecting isomorphisms of the derived category on affine opens

A morphism in the derived category of module sheaves on a scheme is an isomorphism if it is
bijective on the morphisms from all shifts of the module sheaves representing sections over affine
open subsets (`isIso_of_bijective`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
  CategoryTheory.Pretriangulated DerivedCategory

universe u

namespace MathlibExt.AlgebraicGeometry.Detection

open SectionExt

attribute [local instance] HasDerivedCategory.standard

noncomputable section

section General

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [Pretriangulated C] in
lemma injective_shift {z A B : C} (f : A ⟶ B)
    (h : Function.Injective (fun t : z ⟶ A => t ≫ f)) {z' : C} (e : z' ≅ z⟦(1 : ℤ)⟧)
    (w : z' ⟶ A⟦(1 : ℤ)⟧) (hw : w ≫ f⟦(1 : ℤ)⟧' = 0) : w = 0 := by
  obtain ⟨w', hw'⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (e.inv ≫ w)
  have h1 : (w' ≫ f)⟦(1 : ℤ)⟧' = 0 := by
    rw [Functor.map_comp, hw', Category.assoc, hw, comp_zero]
  have h2 : w' ≫ f = 0 := (shiftFunctor C (1 : ℤ)).map_injective (by rw [h1, Functor.map_zero])
  have h3 : w' = 0 := h (by simpa using h2)
  rw [h3, Functor.map_zero] at hw'
  rw [← cancel_epi e.inv, ← hw', comp_zero]

-- The cone of a map which is bijective on morphisms from the shifts of an object.
lemma hom_cone_eq_zero {z : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h : ∀ i : ℤ, Function.Bijective (fun t : z⟦i⟧ ⟶ T.obj₁ => t ≫ T.mor₁)) (i : ℤ)
    (t : z⟦i⟧ ⟶ T.obj₃) : t = 0 := by
  have h1 : t ≫ T.mor₃ = 0 := by
    refine injective_shift T.mor₁ (h (i - 1)).1
      ((shiftFunctorAdd' C (i - 1) 1 i (by omega)).app z) _ ?_
    rw [Category.assoc, comp_distTriang_mor_zero₃₁ _ hT, comp_zero]
  obtain ⟨g, rfl⟩ := T.coyoneda_exact₃ hT t h1
  obtain ⟨g', rfl⟩ := (h i).2 g
  dsimp only
  rw [Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero]

end General

variable {X : Scheme.{u}}

-- A complex with no cohomology over affine opens is acyclic.
lemma isZero_of_hom (N : DerivedCategory X.Modules)
    (h : ∀ V : X.Opens, IsAffineOpen V → ∀ (i : ℤ)
      (t : ((singleFunctor X.Modules 0).obj (Zf V))⟦i⟧ ⟶ N), t = 0) : IsZero N := by
  let K₀ := DerivedCategory.Q.objPreimage N
  let J := (CochainComplex.kInjectiveResolutionFunctor.{u} X.Modules).obj K₀
  have hJ : J.IsKInjective := inferInstance
  let ρ : K₀ ⟶ J := (CochainComplex.kInjectiveResolutionInclusion.{u} X.Modules).app K₀
  have hρ : QuasiIso ρ := CochainComplex.kInjectiveResolutionInclusion_quasiIso.{u} X.Modules K₀
  let e : N ≅ DerivedCategory.Q.obj J :=
    (DerivedCategory.Q.objObjPreimageIso N).symm ≪≫ asIso (DerivedCategory.Q.map ρ)
  have hac : J.Acyclic := by
    intro n
    have hep : Epi (J.toCycles (n - 1) n) := by
      refine (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 fun U t x hx => ?_
      obtain ⟨V, hV, hxV, hVU⟩ : ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ V ≤ U := by
        obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
          X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
        exact ⟨V, hV, hxV, hVU⟩
      let φ : Zf V ⟶ J.cycles n :=
        (secEquiv V _).symm ((J.cycles n).presheaf.map (homOfLE hVU).op t)
      let ψ : (HomologicalComplex.single X.Modules (ComplexShape.up ℤ) n).obj (Zf V) ⟶ J :=
        HomologicalComplex.mkHomFromSingle (φ ≫ J.iCycles n) (fun k hk => by
          rw [Category.assoc, J.iCycles_d, comp_zero])
      have h1 : DerivedCategory.Q.map ψ = 0 := by
        let e₁ : ((singleFunctor X.Modules 0).obj (Zf V))⟦-n⟧ ≅
            DerivedCategory.Q.obj ((HomologicalComplex.single X.Modules
              (ComplexShape.up ℤ) n).obj (Zf V)) :=
          ((singleFunctors X.Modules).shiftIso (-n) n 0 (by omega)).app (Zf V) ≪≫
            (singleFunctorIsoCompQ X.Modules n).app (Zf V)
        have h2 := h V hV (-n) (e₁.hom ≫ DerivedCategory.Q.map ψ ≫ e.inv)
        rw [← cancel_epi e₁.hom, ← cancel_mono e.inv, Category.assoc, h2, comp_zero, zero_comp]
      have h2 : (HomotopyCategory.quotient _ _).map ψ = 0 := by
        apply (CochainComplex.IsKInjective.Qh_map_bijective _ J).1
        have h3 := quotientCompQhIso_hom_naturality ψ
        rw [h1, comp_zero] at h3
        rw [Functor.map_zero]
        exact (cancel_mono ((quotientCompQhIso X.Modules).hom.app J)).1 (h3.trans zero_comp.symm)
      obtain ⟨hh⟩ := (HomotopyCategory.quotient_map_eq_zero_iff ψ).1 h2
      have h3 := hh.comm n
      have h4 : φ = ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n (Zf V)).inv ≫
          hh.hom n (n - 1)) ≫ J.toCycles (n - 1) n := by
        rw [← cancel_mono (J.iCycles n), Category.assoc, J.toCycles_i,
          ← cancel_epi (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n (Zf V)).hom]
        have h5 : ψ.f n = _ := HomologicalComplex.mkHomFromSingle_f _ _
        rw [← h5, h3, dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) by simp),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)]
        simp
      refine ⟨V, hVU, hxV, secEquiv V _ ((HomologicalComplex.singleObjXSelf
        (ComplexShape.up ℤ) n (Zf V)).inv ≫ hh.hom n (n - 1)), ?_⟩
      rw [← secEquiv_comp, ← h4]
      exact Equiv.apply_symm_apply _ _
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    refine IsZero.of_epi_eq_zero (J.homologyπ n) ?_
    rw [← cancel_epi (J.toCycles (n - 1) n), J.toCycles_comp_homologyπ, comp_zero]
  exact ((RightDerivedKInjective.isZero_Q_obj_iff J).2 hac).of_iso e

/-- **Isomorphisms are detected by cohomology over affine open subsets.** Let `f : N ⟶ N'` be a
morphism in the derived category of module sheaves on a scheme. If, for every affine open subset `V`
and every integer `i`, composition with `f` is a bijection from the morphisms `(Zf V)⟦i⟧ ⟶ N` to the
morphisms `(Zf V)⟦i⟧ ⟶ N'`, then `f` is an isomorphism. -/
theorem isIso_of_bijective {N N' : DerivedCategory X.Modules} (f : N ⟶ N')
    (h : ∀ V : X.Opens, IsAffineOpen V → ∀ (i : ℤ), Function.Bijective
      (fun t : ((singleFunctor X.Modules 0).obj (Zf V))⟦i⟧ ⟶ N => t ≫ f)) : IsIso f := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1
    (isZero_of_hom Z fun V hV i t => hom_cone_eq_zero hT (h V hV) i t)

end

end MathlibExt.AlgebraicGeometry.Detection
