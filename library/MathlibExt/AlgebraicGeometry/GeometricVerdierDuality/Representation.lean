/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CompactSupportComparison
public import MathlibExt.AlgebraicGeometry.GeometricVerdierDuality.ConstantCohomology

import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The dualizing complex in terms of cohomology with compact supports

## Main results

* `dualizingForm_bijective`: morphisms from a bounded-below complex `K` of rational sheaves to a
  dualizing complex correspond to linear forms on `H⁰(RΓ_c(K))`.
* `isZero_homology_dualizing`: the cohomology sheaf in degree `-m` of a dualizing complex vanishes
  if the sheaves `ℚ_U`, for `U` in a basis of open sets, have no cohomology with compact supports
  in degree `m`.
* `exists_dualizing_sheaf`: if these sheaves have cohomology with compact supports only in degree
  `N`, a dualizing complex is a shifted sheaf `L[N]`, and morphisms `F ⟶ L` correspond to linear
  forms on `H_c^N(F)`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology

namespace MathlibExt.AlgebraicGeometry.GeometricVerdierDuality

open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.CompactSupportBetti
open MathlibExt.AlgebraicGeometry.CompactSupportComparison
open MathlibExt.HomologicalAlgebra
open MathlibExt.Topology.Sheaves

attribute [local instance] HasDerivedCategory.standard

variable {Z : TopCat.{0}} (D : DualizingComplex Z)

/-- The linear form on `H⁰(RΓ_c(K))` attached to a morphism from a bounded-below complex `K` of
rational sheaves to a dualizing complex. -/
def dualizingForm (K : DerivedCategory.Plus (RationalSheaf Z))
    (φ : DerivedCategory.Plus.ι.obj K ⟶ D.obj) :
    (Functor.derivedHZero (sections Z)).obj K ⟶ ModuleCat.of ℚ ℚ :=
  (DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) 0).map
      ((D.representation.hom.app (op K)).hom φ) ≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} ℚ) 0).hom.app _

/-- Morphisms from a bounded-below complex `K` of rational sheaves to a dualizing complex correspond
bijectively to linear forms on `H⁰(RΓ_c(K))`. -/
theorem dualizingForm_bijective (K : DerivedCategory.Plus (RationalSheaf Z)) :
    Function.Bijective (dualizingForm D K) := by
  have h₁ : Function.Bijective (D.representation.hom.app (op K)).hom :=
    (ConcreteCategory.isIso_iff_bijective (D.representation.hom.app (op K))).1 inferInstance
  exact (InjectiveSingleHom.DerivedCategory.bijective_homologyMap_comp_of_injective
    ((derivedSections Z).obj K) (ModuleCat.of ℚ ℚ) 0).comp h₁

private theorem dualizingForm_comp {K K' : DerivedCategory.Plus (RationalSheaf Z)} (k : K ⟶ K')
    (φ : DerivedCategory.Plus.ι.obj K' ⟶ D.obj) :
    dualizingForm D K (DerivedCategory.Plus.ι.map k ≫ φ) =
      (Functor.derivedHZero (sections Z)).map k ≫ dualizingForm D K' φ := by
  have h := ConcreteCategory.congr_hom (D.representation.hom.naturality k.op) φ
  have h' : (D.representation.hom.app (op K)).hom (DerivedCategory.Plus.ι.map k ≫ φ) =
      (derivedSections Z).map k ≫ (D.representation.hom.app (op K')).hom φ := h
  unfold dualizingForm
  rw [h', Functor.map_comp, Category.assoc]
  rfl

/-! ### Vanishing of the cohomology sheaves -/

/-- Let `B` be a basis of open sets. A morphism `F ⟶ G` of rational sheaves vanishes if, for every
`U` in `B`, its composition with every morphism to `F` from the constant sheaf `ℚ_U` on `U` extended
by zero vanishes. -/
theorem eq_zero_of_forall_constOn {B : Set (Opens Z)} (hB : Opens.IsBasis B)
    {F G : RationalSheaf Z} (h : F ⟶ G)
    (h₀ : ∀ U ∈ B, ∀ s : constOn (U : Set Z) ⟶ F, s ≫ h = 0) : h = 0 := by
  apply Sheaf.hom_ext
  ext V t
  refine TopCat.Sheaf.eq_of_locally_eq' G (fun x : V.unop =>
    (Opens.isBasis_iff_nbhd.1 hB x.2).choose) V.unop
      (fun x => homOfLE (Opens.isBasis_iff_nbhd.1 hB x.2).choose_spec.2.2) (fun x hx => ?_) _ _
        fun x => ?_
  · exact Opens.mem_iSup.2 ⟨⟨x, hx⟩, (Opens.isBasis_iff_nbhd.1 hB hx).choose_spec.2.1⟩
  · obtain ⟨hU, hxU, hUV⟩ := (Opens.isBasis_iff_nbhd.1 hB x.2).choose_spec
    set U := (Opens.isBasis_iff_nbhd.1 hB x.2).choose
    obtain ⟨s, hs⟩ := exists_constOn_hom (F.obj.map (homOfLE hUV).op t)
    have h₁ := ConcreteCategory.congr_hom (h.hom.naturality (homOfLE hUV).op) t
    have h₂ : (h.hom.app (op U)).hom ((s.hom.app (op U)).hom (oneOn U)) = 0 :=
      congrArg (fun k : constOn (U : Set Z) ⟶ G => (k.hom.app (op U)).hom (oneOn U)) (h₀ U hU s)
    rw [hs] at h₂
    exact (h₁.symm.trans h₂).trans (map_zero (G.obj.map (homOfLE hUV).op).hom).symm

/-- The isomorphism between a rational sheaf placed in degree `j = -m` and the shift by `m` of the
sheaf placed in degree zero. -/
def singleShiftIso (F : RationalSheaf Z) (m j : ℤ) (h : m + j = 0) :
    (DerivedCategory.singleFunctor (RationalSheaf Z) j).obj F ≅
      DerivedCategory.Plus.ι.obj
        (((DerivedCategory.Plus.singleFunctor (RationalSheaf Z) 0).obj F)⟦m⟧) :=
  (((DerivedCategory.singleFunctors (RationalSheaf Z)).shiftIso m j 0 h).app F).symm ≪≫
    ((DerivedCategory.Plus.ι.commShiftIso m).app
      ((DerivedCategory.Plus.singleFunctor (RationalSheaf Z) 0).obj F)).symm

/-- Let `B` be a basis of open sets, and write `ℚ_U` for the constant sheaf on `U` extended by zero.
If `H⁰(RΓ_c(ℚ_U[m]))` vanishes for all `U` in `B`, then the cohomology sheaf of a dualizing complex
in degree `j = -m` vanishes. -/
theorem isZero_homology_dualizing {B : Set (Opens Z)} (hB : Opens.IsBasis B) (m j : ℤ)
    (h : m + j = 0)
    (hv : ∀ U ∈ B, IsZero ((Functor.derivedH (sections Z) m).obj (constOn (U : Set Z)))) :
    IsZero ((DerivedCategory.homologyFunctor (RationalSheaf Z) j).obj D.obj) := by
  let K := DerivedCategory.Q.objPreimage D.obj
  let e : DerivedCategory.Q.obj K ≅ D.obj := DerivedCategory.Q.objObjPreimageIso D.obj
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor (RationalSheaf Z) j).mapIso e.symm ≪≫
    (DerivedCategory.homologyFunctorFactors (RationalSheaf Z) j).app K)
  have hπ : K.homologyπ j = 0 := by
    refine eq_zero_of_forall_constOn hB _ fun U hU s => ?_
    let σ : (HomologicalComplex.single (RationalSheaf Z) (ComplexShape.up ℤ) j).obj
        (constOn (U : Set Z)) ⟶ K :=
      HomologicalComplex.mkHomFromSingle (s ≫ K.iCycles j) (fun k _ => by simp)
    let σ' : (DerivedCategory.singleFunctor (RationalSheaf Z) j).obj (constOn (U : Set Z)) ⟶
        DerivedCategory.Q.obj K := DerivedCategory.Q.map σ
    have hσ' : σ' = 0 := by
      rw [← cancel_mono e.hom, zero_comp,
        ← cancel_epi (singleShiftIso (constOn (U : Set Z)) m j h).inv, comp_zero]
      apply (dualizingForm_bijective D _).1
      exact (hv U hU).eq_of_src _ _
    have hσ : HomologicalComplex.homologyMap σ j = 0 := by
      have h₁ := (DerivedCategory.homologyFunctorFactors (RationalSheaf Z) j).hom.naturality σ
      have h₂ : (DerivedCategory.homologyFunctor (RationalSheaf Z) j).map
          (DerivedCategory.Q.map σ) = 0 := by
        rw [show DerivedCategory.Q.map σ = 0 from hσ', Functor.map_zero]
      rw [← cancel_epi ((DerivedCategory.homologyFunctorFactors (RationalSheaf Z) j).hom.app _)]
      refine h₁.symm.trans ?_
      rw [Functor.comp_map, h₂, zero_comp, comp_zero]
    have hs : (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) j
        (constOn (U : Set Z))).inv ≫ HomologicalComplex.cyclesMap σ j = s := by
      rw [← cancel_mono (K.iCycles j), Category.assoc, HomologicalComplex.cyclesMap_i,
        HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc,
        HomologicalComplex.mkHomFromSingle_f, Iso.inv_hom_id_assoc]
    rw [← hs, Category.assoc, ← HomologicalComplex.homologyπ_naturality, hσ, comp_zero, comp_zero]
  have : Epi (K.homologyπ j) := inferInstance
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (K.homologyπ j), hπ, zero_comp, zero_comp]

/-- Suppose that, for `U` in a basis of open sets, the constant sheaf on `U` extended by zero has
cohomology with compact supports only in degree `N`. Then a dualizing complex is isomorphic to
`L[N]` for a rational sheaf `L` with a linear form `θ` on `H_c^N(L)`, such that `g ↦ θ ∘ H_c^N(g)`
is a bijection from the morphisms `F ⟶ L` to the linear forms on `H_c^N(F)`, for every rational
sheaf `F`. -/
theorem exists_dualizing_sheaf {B : Set (Opens Z)} (hB : Opens.IsBasis B) (N : ℕ)
    (hv : ∀ U ∈ B, ∀ m : ℕ, m ≠ N → Subsingleton (HcOn m (U : Set Z))) :
    ∃ L : RationalSheaf Z,
      Nonempty (D.obj ≅ ((DerivedCategory.singleFunctor (RationalSheaf Z) 0).obj L)⟦(N : ℤ)⟧) ∧
      ∃ θ : (Hc Z N).obj L ⟶ ModuleCat.of ℚ ℚ, ∀ F : RationalSheaf Z,
        Function.Bijective fun g : F ⟶ L => (Hc Z N).map g ≫ θ := by
  have hzero : ∀ j : ℤ, j ≠ -(N : ℤ) →
      IsZero ((DerivedCategory.homologyFunctor (RationalSheaf Z) j).obj D.obj) := by
    intro j hj
    refine isZero_homology_dualizing D hB (-j) j (neg_add_cancel j) fun U hU => ?_
    rcases lt_or_ge (-j) 0 with h | h
    · exact Functor.isZero_derivedH_of_neg (sections Z) h _
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h
      rw [hm]
      have := hv U hU m (by omega)
      exact (ModuleCat.isZero_of_subsingleton ((Hc Z m).obj (constOn (U : Set Z)))).of_iso
        ((hcIsoDerivedH Z m).app _).symm
  have hGE : D.obj.IsGE (-(N : ℤ)) :=
    (DerivedCategory.isGE_iff _ _).2 fun i hi => hzero i hi.ne
  have hLE : D.obj.IsLE (-(N : ℤ)) :=
    (DerivedCategory.isLE_iff _ _).2 fun i hi => hzero i hi.ne'
  obtain ⟨L, ⟨e⟩⟩ :=
    DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE D.obj (-(N : ℤ))
  refine ⟨L, ⟨e ≪≫ (((DerivedCategory.singleFunctors (RationalSheaf Z)).shiftIso
    (N : ℤ) (-(N : ℤ)) 0 (add_neg_cancel _)).app L).symm⟩, ?_⟩
  let e' : DerivedCategory.Plus.ι.obj
      (((DerivedCategory.Plus.singleFunctor (RationalSheaf Z) 0).obj L)⟦(N : ℤ)⟧) ≅ D.obj :=
    (singleShiftIso L N (-(N : ℤ)) (add_neg_cancel _)).symm ≪≫ e.symm
  let θ' : (Functor.derivedH (sections Z) N).obj L ⟶ ModuleCat.of ℚ ℚ := dualizingForm D _ e'.hom
  refine ⟨(hcIsoDerivedH Z N).hom.app L ≫ θ', fun F => ?_⟩
  have h₁ : Function.Bijective fun g : F ⟶ L => (Functor.derivedH (sections Z) N).map g ≫ θ' := by
    have h₂ : (fun g : F ⟶ L => (Functor.derivedH (sections Z) N).map g ≫ θ') =
        dualizingForm D _ ∘ (fun k => k ≫ e'.hom) ∘
          (fun k => (DerivedCategory.Plus.ι (C := RationalSheaf Z)).map k) ∘
          (fun k => (shiftFunctor (DerivedCategory.Plus (RationalSheaf Z)) (N : ℤ)).map k) ∘
          (fun g => (DerivedCategory.Plus.singleFunctor (RationalSheaf Z) 0).map g) := by
      funext g
      exact (dualizingForm_comp D _ e'.hom).symm
    rw [h₂]
    refine (dualizingForm_bijective D _).comp (Function.Bijective.comp ?_
      (Function.Bijective.comp ?_ (Function.Bijective.comp ?_ ?_)))
    · exact ⟨fun a b h => (cancel_mono e'.hom).1 h, fun b => ⟨b ≫ e'.inv, by simp⟩⟩
    · exact ⟨Functor.map_injective _, Functor.map_surjective _⟩
    · exact ⟨Functor.map_injective _, Functor.map_surjective _⟩
    · exact ⟨Functor.map_injective _, Functor.map_surjective _⟩
  have h₃ : (fun g : F ⟶ L => (Hc Z N).map g ≫ (hcIsoDerivedH Z N).hom.app L ≫ θ') =
      (fun k => (hcIsoDerivedH Z N).hom.app F ≫ k) ∘
        fun g : F ⟶ L => (Functor.derivedH (sections Z) N).map g ≫ θ' := by
    funext g
    rw [Function.comp_apply, ← Category.assoc, (hcIsoDerivedH Z N).hom.naturality g,
      Category.assoc]
  rw [h₃]
  refine Function.Bijective.comp ?_ h₁
  exact ⟨fun a b h => (cancel_epi ((hcIsoDerivedH Z N).hom.app F)).1 h,
    fun b => ⟨(hcIsoDerivedH Z N).inv.app F ≫ b, by simp⟩⟩

end MathlibExt.AlgebraicGeometry.GeometricVerdierDuality
