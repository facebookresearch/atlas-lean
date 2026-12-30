/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.AlgObjects

/-!
# Classes on affine objects and idempotent global sections

For an affine object `W` of the pro-étale site and idempotent functions on `W`: classes that vanish
on a closed subobject vanish on an idempotent neighbourhood of it, classes that vanish on an
idempotent cover vanish, and classes on two complementary clopens glue.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian
open TopologicalSpace

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

variable {S : Scheme.{u}}

-- The ring of functions of an object.
abbrev funs (W : S.ProEt) : CommRingCat.{u} := Γ((toScheme S).obj W, ⊤)

-- Pullback of functions.
noncomputable abbrev pullFun {T W : S.ProEt} (s : T ⟶ W) : funs W →+* funs T :=
  ((toScheme S).map s).appTop.hom

theorem pullFun_comp {T W Z : S.ProEt} (s : T ⟶ W) (t : W ⟶ Z) (r : funs Z) :
    pullFun (s ≫ t) r = pullFun s (pullFun t r) := by
  simp only [pullFun, Functor.map_comp, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
    RingHom.comp_apply]

-- The locus where a function is invertible.
abbrev locus (W : S.ProEt) (c : funs W) : ((toScheme S).obj W).Opens :=
  ((toScheme S).obj W).basicOpen c

theorem range_subset_locus {T W : S.ProEt} (s : T ⟶ W) {c : funs W} (hc : pullFun s c = 1) :
    Set.range ((toScheme S).map s) ⊆ locus W c := by
  rintro _ ⟨t, rfl⟩
  have h1 : (toScheme S).map s ⁻¹ᵁ ((toScheme S).obj W).basicOpen c =
      ((toScheme S).obj T).basicOpen (((toScheme S).map s).appTop c) :=
    Scheme.preimage_basicOpen_top _ c
  have h2 : ((toScheme S).map s).appTop c = 1 := hc
  have h3 : t ∈ ((toScheme S).obj T).basicOpen (((toScheme S).map s).appTop c) := by
    rw [h2, Scheme.basicOpen_one]
    trivial
  rw [← h1] at h3
  exact h3

variable (F : Sheaf (ProEt.topology S) Ab.{u + 1})

section Transport

variable {W : S.ProEt} (hW : IsAffine ((toScheme S).obj W))

-- An affine object is the spectrum of its ring of functions.
noncomputable def isoFuns (W : S.ProEt) (hW : IsAffine ((toScheme S).obj W)) :
    (toScheme S).obj W ≅ Spec (.of (funs W)) := ((toScheme S).obj W).isoSpec

-- The spectrum of the ring of functions, as an object.
noncomputable abbrev specFuns (W : S.ProEt) (hW : IsAffine ((toScheme S).obj W)) : S.ProEt :=
  algObj W (isoFuns W hW) (funs W) inferInstance

theorem weaklyEtale_specFuns (W : S.ProEt) (hW : IsAffine ((toScheme S).obj W)) :
    WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap (funs W) (funs W))) ≫
      (isoFuns W hW).inv) := by
  rw [MorphismProperty.cancel_right_of_respectsIso @WeaklyEtale, weaklyEtale_SpecMap_iff]
  infer_instance

-- The comparison with the spectrum.
noncomputable def specFunsι (W : S.ProEt) (hW : IsAffine ((toScheme S).obj W)) :
    specFuns W hW ⟶ W := overι W _ (weaklyEtale_specFuns W hW)

theorem map_specFuns_ι : (toScheme S).map (specFunsι W hW) = (isoFuns W hW).inv := by
  change Spec.map (CommRingCat.ofHom (algebraMap (funs W) (funs W))) ≫ _ = _
  have h : CommRingCat.ofHom (algebraMap (funs W) (funs W)) = 𝟙 _ := rfl
  rw [h, Spec.map_id, Category.id_comp]

-- The inverse of the comparison with the spectrum.
noncomputable def toSpecFuns (W : S.ProEt) (hW : IsAffine ((toScheme S).obj W)) :
    W ⟶ specFuns W hW :=
  overLift W _ (weaklyEtale_specFuns W hW) (𝟙 W) (isoFuns W hW).hom (by
    have h : CommRingCat.ofHom (algebraMap (funs W) (funs W)) = 𝟙 _ := rfl
    rw [h, Spec.map_id, Category.id_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id])

theorem toSpecFuns_ι : toSpecFuns W hW ≫ specFunsι W hW = 𝟙 W :=
  overLift_ι W _ (weaklyEtale_specFuns W hW) _ _ _

theorem map_toSpecFuns_mem (c : funs W) (w : (toScheme S).obj W) :
    (toScheme S).map (toSpecFuns W hW) w ∈ PrimeSpectrum.basicOpen (R := funs W) c ↔
      w ∈ locus W c := by
  have h1 : ((toScheme S).obj W).isoSpec.hom ⁻¹ᵁ (PrimeSpectrum.basicOpen (R := funs W) c) =
      ((toScheme S).obj W).basicOpen c := by
    change ((toScheme S).obj W).toSpecΓ ⁻¹ᵁ _ = _
    exact Scheme.toSpecΓ_preimage_basicOpen _ c
  exact iff_of_eq (congrArg (fun O : ((toScheme S).obj W).Opens ↦ w ∈ O) h1)

variable {F}

-- Vanishing on the locus of a function can be checked on the spectrum.
theorem res_locus_eq_zero {q : ℕ}
    {z : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj W) F q}
    {c : funs W}
    (h : res.{u + 1} _ F (restrictι (specFuns W hW) (PrimeSpectrum.basicOpen (R := funs W) c))
      (res.{u + 1} _ F (specFunsι W hW) z) = 0) :
    res.{u + 1} _ F (restrictι W (locus W c)) z = 0 := by
  have h1 := res_eq_zero_of_range_subset' _ F h (restrictι W (locus W c) ≫ toSpecFuns W hW) (by
    rintro _ ⟨w, rfl⟩
    rw [Functor.map_comp, Scheme.Hom.comp_apply]
    exact (map_toSpecFuns_mem hW c _).2 w.2)
  rwa [← res_comp, Category.assoc, toSpecFuns_ι, Category.comp_id] at h1

-- Vanishing on the spectrum can be checked on the locus of a function.
theorem res_basicOpen_eq_zero {q : ℕ}
    {z : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj W) F q} {c : funs W}
    (h : res.{u + 1} _ F (restrictι W (locus W c)) z = 0) :
    res.{u + 1} _ F (restrictι (specFuns W hW) (PrimeSpectrum.basicOpen (R := funs W) c))
      (res.{u + 1} _ F (specFunsι W hW) z) = 0 := by
  rw [← res_comp]
  refine res_eq_zero_of_range_subset' _ F h _ ?_
  rintro _ ⟨w, rfl⟩
  rw [Functor.map_comp, Scheme.Hom.comp_apply, map_specFuns_ι hW]
  refine (map_toSpecFuns_mem hW c _).1 ?_
  have h2 : ∀ p : Spec (.of (funs W)), (isoFuns W hW).hom ((isoFuns W hW).inv p) = p := fun p ↦ by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  have h3 := h2 ((toScheme S).map (restrictι (specFuns W hW)
    (PrimeSpectrum.basicOpen (R := funs W) c)) w)
  refine (congrArg (· ∈ PrimeSpectrum.basicOpen (R := funs W) c) h3).mpr ?_
  exact w.2

theorem eq_zero_of_res_specFuns {q : ℕ}
    {z : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj W) F q}
    (h : res.{u + 1} _ F (specFunsι W hW) z = 0) : z = 0 := by
  rw [← res_id.{u + 1} _ F z, ← toSpecFuns_ι hW, res_comp, h]
  exact map_zero _

include hW in
-- **Clopen descent** with idempotent functions.
theorem eq_zero_of_locus_cover {q : ℕ}
    {z : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj W) F q}
    (h : ∀ 𝔪 : Ideal (funs W), 𝔪.IsMaximal → ∃ c : funs W, IsIdempotentElem c ∧ c ∉ 𝔪 ∧
      res.{u + 1} _ F (restrictι W (locus W c)) z = 0) : z = 0 := by
  refine eq_zero_of_res_specFuns hW ?_
  refine eq_zero_of_idempotent_cover (isoFuns W hW) inferInstance F _ fun 𝔪 h𝔪 ↦ ?_
  obtain ⟨c, hc, hc𝔪, hz⟩ := h 𝔪 h𝔪
  exact ⟨c, hc, hc𝔪, res_basicOpen_eq_zero hW hz⟩

include hW in
-- **Vanishing near a closed subobject.**
theorem exists_locus_res_eq_zero {T : S.ProEt} (hT : IsAffine ((toScheme S).obj T)) (s : T ⟶ W)
    (hs : Function.Surjective (pullFun s))
    (hker : ∀ r, pullFun s r = 0 → ∃ c, IsIdempotentElem c ∧ pullFun s c = 1 ∧ c * r = 0)
    (hF : ∀ q, AffineInj F q) {q : ℕ}
    (z : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj W) F q)
    (hz : res.{u + 1} _ F s z = 0) :
    ∃ c : funs W, IsIdempotentElem c ∧ pullFun s c = 1 ∧
      res.{u + 1} _ F (restrictι W (locus W c)) z = 0 := by
  let _ : Algebra (funs W) (funs T) := (pullFun s).toAlgebra
  have hC : Algebra.WeaklyEtale (funs W) (funs T) :=
    (weaklyEtale_appTop_iff hT hW ((toScheme S).map s)).1 inferInstance
  let φ : funs W →ₐ[funs W] funs T := Algebra.ofId _ _
  have hnat : Spec.map (CommRingCat.ofHom (algebraMap (funs W) (funs T))) ≫
      (isoFuns W hW).inv = (isoFuns T hT).inv ≫ (toScheme S).map s := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (Scheme.toSpecΓ_naturality ((toScheme S).map s)).symm
  -- the comparison `Spec Γ(T) → T`
  let k : algObj W (isoFuns W hW) (funs T) hC ⟶ T :=
    MorphismProperty.Over.homMk (isoFuns T hT).inv (by
      refine Eq.trans ?_
        (congrArg (fun t : _ ⟶ (toScheme S).obj W ↦ t ≫ (W.hom : (toScheme S).obj W ⟶ S))
        hnat).symm
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg ((isoFuns T hT).inv ≫ ·) ?_
      exact (Over.w ((ProEt.forget S).map s)).symm) trivial
  have hk : algObjMap W (isoFuns W hW) inferInstance hC φ ≫
      (specFunsι W hW) = k ≫ s := by
    apply (toScheme S).map_injective
    rw [Functor.map_comp, Functor.map_comp, map_specFuns_ι hW]
    exact hnat
  obtain ⟨c, hc, hc1, hcz⟩ := exists_idempotent_res_eq_zero (isoFuns W hW)
    inferInstance hC φ hs hker F hF (res.{u + 1} _ F (specFunsι W hW) z) (by
      rw [← res_comp, hk, res_comp, hz]
      exact map_zero _)
  exact ⟨c, hc, hc1, res_locus_eq_zero hW hcz⟩

end Transport

section Glue

variable {W : S.ProEt} {F}

-- **Gluing** of classes on complementary clopens.
theorem exists_glue {c : funs W} (hc : IsIdempotentElem c) {q : ℕ}
    (y₁ y₂ : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj W) F q) :
    ∃ y, res.{u + 1} _ F (restrictι W (locus W c)) y = res.{u + 1} _ F (restrictι W (locus W c))
      y₁ ∧
      res.{u + 1} _ F (restrictι W (locus W (1 - c))) y =
        res.{u + 1} _ F (restrictι W (locus W (1 - c))) y₂ := by
  let J := ProEt.topology S
  let O : ULift.{u} Bool → ((toScheme S).obj W).Opens := fun i ↦
    cond i.down (locus W c) (locus W (1 - c))
  have hinter : locus W c ⊓ locus W (1 - c) = ⊥ := by
    rw [← Scheme.basicOpen_mul, mul_sub, mul_one, hc.eq, sub_self, Scheme.basicOpen_zero]
  have hcov : ∀ w, ∃ i, w ∈ O i := fun w ↦ by
    by_cases h : w ∈ locus W c
    · exact ⟨⟨true⟩, h⟩
    · refine ⟨⟨false⟩, ?_⟩
      change w ∈ ((toScheme S).obj W).basicOpen (1 - c)
      rw [Scheme.mem_basicOpen_top] at h ⊢
      rw [map_sub, map_one]
      exact (IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_left h
  have hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j) := by
    rintro ⟨i⟩ ⟨j⟩ hij
    rw [disjoint_iff]
    cases i <;> cases j
    · exact absurd rfl hij
    · exact (inf_comm _ _).trans hinter
    · exact hinter
    · exact absurd rfl hij
  -- the projector on `D(c)`
  let P := (freeSheaf.{u + 1} J).obj W
  have hproj : ∀ b : Bool, ∃ π : P ⟶ P, ∀ b' : Bool,
      (freeSheaf.{u + 1} J).map (restrictι W (O ⟨b'⟩)) ≫ π =
        if b' = b then (freeSheaf.{u + 1} J).map (restrictι W (O ⟨b'⟩)) else 0 := fun b ↦ by
    obtain ⟨t, ht⟩ := (bijective_sections_of_disjoint O hcov hdisj P).2 fun i ↦
      freeSheafHomEquiv.{u + 1} J _ P
        (if i.down = b then (freeSheaf.{u + 1} J).map (restrictι W (O i)) else 0)
    refine ⟨(freeSheafHomEquiv.{u + 1} J W P).symm t, fun b' ↦ ?_⟩
    apply (freeSheafHomEquiv.{u + 1} J _ P).injective
    rw [freeSheafHomEquiv_naturality, Equiv.apply_symm_apply]
    exact congrFun ht ⟨b'⟩
  obtain ⟨π₁, hπ₁⟩ := hproj true
  obtain ⟨π₂, hπ₂⟩ := hproj false
  refine ⟨pull π₁ y₁ + pull π₂ y₂, ?_, ?_⟩
  · have h1 := hπ₁ true
    have h2 := hπ₂ true
    simp only [ite_true, Bool.true_eq_false, ite_false] at h1 h2
    change pull _ _ = pull _ _
    rw [map_add, ← pull_comp, ← pull_comp]
    exact (congrArg₂ (· + ·) (congrArg (fun t ↦ pull t y₁) h1)
      ((congrArg (fun t ↦ pull t y₂) h2).trans (pull_zero_map _))).trans (add_zero _)
  · have h1 := hπ₁ false
    have h2 := hπ₂ false
    simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2
    change pull _ _ = pull _ _
    rw [map_add, ← pull_comp, ← pull_comp]
    exact (congrArg₂ (· + ·) ((congrArg (fun t ↦ pull t y₁) h1).trans (pull_zero_map _))
      (congrArg (fun t ↦ pull t y₂) h2)).trans (zero_add _)

-- Classes that agree on the locus of `c` agree along morphisms that send `c` to `1`.
theorem res_eq_of_locus {T : S.ProEt} (s : T ⟶ W) {c : funs W} (hc : pullFun s c = 1) {q : ℕ}
    {y y' : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology S)).obj W) F q}
    (h : res.{u + 1} _ F (restrictι W (locus W c)) y =
      res.{u + 1} _ F (restrictι W (locus W c)) y') :
    res.{u + 1} _ F s y = res.{u + 1} _ F s y' := by
  have h1 : res.{u + 1} _ F (restrictι W (locus W c)) (y - y') = 0 := by
    change pull _ _ = 0
    rw [map_sub]
    exact sub_eq_zero.2 h
  have h2 := res_eq_zero_of_range_subset' _ F h1 s (range_subset_locus s hc)
  change pull _ _ = 0 at h2
  rw [map_sub] at h2
  exact sub_eq_zero.1 h2

end Glue

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
