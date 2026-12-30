/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.EulerCharacteristic
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Cohomology through an injective resolution

Let `f : X ⟶ Spec K` be a scheme over a field, and `I` an injective resolution of a sheaf of modules
`E` on `X`.

* `nonempty_homology_secComplex`: the homology in degree `n` of the global sections of `I` is the
  cohomology `H f E n`.
* `isZero_homology_secComplex`: this complex has no homology in negative degrees.
* `finrank_homology`: for a short complex of finite-dimensional vector spaces, the dimension of the
  middle term is the sum of the dimensions of the homology and of the two images.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries CochainComplex.HomComplex SectionExt

universe u

/-! ### Homology of short complexes of vector spaces -/

section Homology

variable {K : Type u} [Field K] (S : ShortComplex (ModuleCat.{u} K))

private theorem nonempty_homology_equiv {M : Type*} [AddCommGroup M] [Module K M]
    (φ : LinearMap.ker S.g.hom →ₗ[K] M) (hφ : Function.Surjective φ)
    (hk : ∀ x, φ x = 0 ↔ ∃ y, S.f.hom y = x.1) : Nonempty (S.homology ≃ₗ[K] M) := by
  have h : LinearMap.range S.moduleCatToCycles = LinearMap.ker φ := by
    ext x
    rw [LinearMap.mem_ker, hk]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩
  exact ⟨S.moduleCatHomologyIso.toLinearEquiv.trans ((Submodule.quotEquivOfEq _ _ h).trans
    (φ.quotKerEquivOfSurjective hφ))⟩

theorem finrank_homology [Module.Finite K S.X₂] :
    Module.finrank K S.homology + Module.finrank K (LinearMap.range S.f.hom) +
      Module.finrank K (LinearMap.range S.g.hom) = Module.finrank K S.X₂ := by
  have h₁ : Module.finrank K S.homology =
      Module.finrank K (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  have h₂ : Module.finrank K (LinearMap.range S.moduleCatToCycles) =
      Module.finrank K (LinearMap.range S.f.hom) := by
    have h : (LinearMap.range S.moduleCatToCycles).map (LinearMap.ker S.g.hom).subtype =
        LinearMap.range S.f.hom := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨_, ⟨y, rfl⟩, rfl⟩
    rw [← Submodule.finrank_map_subtype_eq, h]
  rw [h₁, ← h₂, Submodule.finrank_quotient_add_finrank, add_comm,
    LinearMap.finrank_range_add_finrank_ker]

end Homology

/-! ### Cohomology through an injective resolution -/

section Resolution

variable {X : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K))

-- Morphisms from the sheaf representing the global sections are global sections.
private def secHomEquiv (M : X.Modules) : letI := linearOf f
    (Zf (⊤ : X.Opens) ⟶ M) ≃ₗ[K] Sec f M :=
  letI := linearOf f
  { secEquiv ⊤ M with
    map_add' := secEquiv_add
    map_smul' := fun c φ ↦ by
      change secEquiv ⊤ M (c • φ) = globalScalarMap f c • secEquiv ⊤ M φ
      rw [secEquiv_eq, secEquiv_eq]
      exact app_smul_hom f c _ _ }

private theorem secHomEquiv_comp {M N : X.Modules} (φ : Zf (⊤ : X.Opens) ⟶ M) (ψ : M ⟶ N) :
    letI := linearOf f
    secHomEquiv f N (φ ≫ ψ) = (sectionsFunctor f).map ψ (secHomEquiv f M φ) :=
  secEquiv_comp φ ψ

variable {E : X.Modules} (I : InjectiveResolution E)

-- The complex of global sections of an injective resolution.
abbrev secComplex : CochainComplex (ModuleCat.{u} K) ℤ :=
  ((sectionsFunctor f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex

theorem nonempty_homology_secComplex (n : ℕ) :
    Nonempty ((secComplex f I).homology (n : ℤ) ≃ₗ[K] H f E n) := by
  let _ := linearOf f
  let A := Zf (⊤ : X.Opens)
  let J := I.cochainComplex
  let S := (secComplex f I).sc' ((n : ℤ) - 1) n (n + 1)
  have e : (secComplex f I).homology (n : ℤ) ≅ S.homology :=
    ShortComplex.homologyMapIso ((secComplex f I).isoSc' _ _ _ (by simp) (by simp))
  -- the cocycle of a global section
  have hz (x : LinearMap.ker S.g.hom) :
      (secHomEquiv f (J.X n)).symm x.1 ≫ J.d n (n + 1) = 0 := by
    refine (secHomEquiv f (J.X (n + 1))).injective ?_
    rw [secHomEquiv_comp, LinearEquiv.apply_symm_apply, map_zero]
    exact x.2
  let c (x : LinearMap.ker S.g.hom) :
      Cocycle ((CochainComplex.singleFunctor X.Modules 0).obj A) J (n : ℤ) :=
    Cocycle.fromSingleMk ((secHomEquiv f (J.X n)).symm x.1) (zero_add _) (n + 1) rfl (hz x)
  let φ₀ : LinearMap.ker S.g.hom →ₗ[K]
      CohomologyClass ((CochainComplex.singleFunctor X.Modules 0).obj A) J (n : ℤ) :=
    { toFun := fun x ↦ CohomologyClass.mk (c x)
      map_add' := fun x y ↦ by
        rw [← CohomologyClass.mk_add]
        congr 1
        refine Eq.trans ?_ (Cocycle.fromSingleMk_add _ _ _ _ _ (hz x) (hz y))
        simp only [c]
        congr 1
        exact map_add _ _ _
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, ← CohomologyClass.mk_smul]
        congr 1
        refine Eq.trans ?_ (Cocycle.fromSingleMk_smul _ _ _ _ _ (hz x))
        simp only [c]
        congr 1
        exact map_smul _ _ _ }
  let e₁ : CohomologyClass ((CochainComplex.singleFunctor X.Modules 0).obj A) J (n : ℤ) ≃ₗ[K]
      H f E n := (I.extLinearEquivCohomologyClass (R₀ := K) (X := A) (n := n)).symm
  let φ : LinearMap.ker S.g.hom →ₗ[K] H f E n := e₁.toLinearMap ∘ₗ φ₀
  have hφ : Function.Surjective φ := by
    refine e₁.surjective.comp fun α ↦ ?_
    obtain ⟨z, rfl⟩ := CohomologyClass.mk_surjective α
    obtain ⟨g, hg, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add _) (n + 1) rfl
    refine ⟨⟨secHomEquiv f (J.X n) g, ?_⟩, ?_⟩
    · have h := secHomEquiv_comp f g (J.d n (n + 1))
      rw [hg, map_zero] at h
      exact h.symm
    · change CohomologyClass.mk (c _) = _
      congr 1
      simp only [c]
      congr 1
      exact LinearEquiv.symm_apply_apply _ _
  obtain ⟨e'⟩ := nonempty_homology_equiv S φ hφ fun x ↦ by
    have h₁ : φ x = 0 ↔ φ₀ x = 0 := e₁.map_eq_zero_iff
    have h₂ : φ₀ x = 0 ↔ c x ∈ coboundaries _ _ _ := CohomologyClass.mk_eq_zero_iff _
    rw [h₁, h₂, Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ ((n : ℤ) - 1) (by simp)]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨secHomEquiv f _ g, ?_⟩
      have h := secHomEquiv_comp f g (J.d ((n : ℤ) - 1) n)
      rw [hg, LinearEquiv.apply_symm_apply] at h
      exact h.symm
    · rintro ⟨y, hy⟩
      refine ⟨(secHomEquiv f _).symm y, (secHomEquiv f _).injective ?_⟩
      rw [secHomEquiv_comp, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact hy
  exact ⟨e.toLinearEquiv.trans e'⟩

theorem isZero_homology_secComplex {n : ℤ} (hn : n < 0) :
    IsZero ((secComplex f I).homology n) := by
  refine ((secComplex f I).exactAt_iff_isZero_homology n).1 (HomologicalComplex.ExactAt.of_isZero
    ((sectionsFunctor f).map_isZero ?_))
  exact I.cochainComplex.isZero_of_isStrictlyGE 0 n hn

end Resolution

end MathlibExt.AlgebraicGeometry.ModulesCohomology
