/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GaloisDescent

/-!
# Tests for Galois descent of morphisms of schemes
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

namespace MathlibExtTest.AlgebraicGeometry.GaloisDescent

universe u

section Galois

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  (X : Over (Spec (CommRingCat.of k)))

-- A morphism `X_K ⟶ Y` that factors through the projection to `X` is Galois-invariant.
example {Y : Scheme.{u}} (f₀ : X.left ⟶ Y) (σ : K ≃ₐ[k] K) :
    galoisSchemeOperator X K σ ≫ pullback.fst X.hom (fieldMap k K) ≫ f₀ =
      pullback.fst X.hom (fieldMap k K) ≫ f₀ :=
  (exists_fst_comp_eq_iff_forall_galoisSchemeOperator_comp_eq _).mp ⟨f₀, rfl⟩ σ

-- Its descended morphism is `f₀` itself: the factorization is unique.
example {Y : Scheme.{u}} (f₀ g : X.left ⟶ Y)
    (h : pullback.fst X.hom (fieldMap k K) ≫ g = pullback.fst X.hom (fieldMap k K) ≫ f₀) :
    g = f₀ :=
  (existsUnique_fst_comp_eq_of_forall_galoisSchemeOperator_comp_eq
    (pullback.fst X.hom (fieldMap k K) ≫ f₀) fun σ ↦ by simp).unique h rfl

-- A Galois-invariant morphism descends.
example {Y : Scheme.{u}} (f : geometricFibre X K ⟶ Y)
    (hf : ∀ σ : K ≃ₐ[k] K, galoisSchemeOperator X K σ ≫ f = f) :
    ∃ f₀ : X.left ⟶ Y, pullback.fst X.hom (fieldMap k K) ≫ f₀ = f :=
  (exists_fst_comp_eq_iff_forall_galoisSchemeOperator_comp_eq f).mpr hf

-- Two morphisms into `X_K` with the same image in `X` are not separated by an invariant `f`.
example {Y Z : Scheme.{u}} (f : geometricFibre X K ⟶ Y)
    (hf : ∀ σ : K ≃ₐ[k] K, galoisSchemeOperator X K σ ≫ f = f) (a b : Z ⟶ geometricFibre X K)
    (hab : a ≫ pullback.fst X.hom (fieldMap k K) = b ≫ pullback.fst X.hom (fieldMap k K)) :
    a ≫ f = b ≫ f :=
  comp_eq_comp_of_forall_galoisSchemeOperator_comp_eq hf a b hab

-- The identity of `X_K` is the base change of exactly one morphism over `k`, the identity.
example : ∃! f : X ⟶ X, ((Over.pullback (fieldMap k K)).map f).left = 𝟙 (geometricFibre X K) :=
  existsUnique_pullback_map_left_eq_of_forall_galoisSchemeOperator_comp_eq_comp _ (by simp)
    (by simp)

-- The base change of a morphism over `k` commutes with the Galois actions.
example {Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) (σ : K ≃ₐ[k] K) :
    galoisSchemeOperator X K σ ≫ ((Over.pullback (fieldMap k K)).map f).left =
      ((Over.pullback (fieldMap k K)).map f).left ≫ galoisSchemeOperator Y K σ :=
  (exists_pullback_map_left_eq_iff_forall_galoisSchemeOperator_comp_eq_comp _
    (by simp [Over.pullback_map_left])).mp ⟨f, rfl⟩ σ

-- On `Spec K`, the identity and `Spec σ` agree over `Spec k`, so they differ locally by some
-- Galois automorphism.
example (σ : K ≃ₐ[k] K) (z : Spec (CommRingCat.of K)) :
    ∃ (U : (Spec (CommRingCat.of K)).Opens) (τ : K ≃ₐ[k] K), z ∈ U ∧
      U.ι ≫ Spec.map (CommRingCat.ofHom (σ : K →+* K)) =
        U.ι ≫ 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (τ : K →+* K)) := by
  refine Scheme.exists_mem_and_ι_comp_eq_comp_specMap_algEquiv (𝟙 _) _ ?_ z
  rw [Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext x
  simp

end Galois

-- For any field extension, not necessarily finite or Galois, the projection `X_K ⟶ X` is an
-- effective epimorphism.
example {k K : Type u} [Field k] [Field K] [Algebra k K] (X : Over (Spec (CommRingCat.of k))) :
    EffectiveEpi (pullback.fst X.hom (fieldMap k K)) :=
  effectiveEpi_of_isPullback_specMap_algebraMap (IsPullback.of_hasPullback _ _)

-- For the trivial extension `K/K` every morphism out of `X_K` descends, uniquely.
example {K : Type u} [Field K] (X : Over (Spec (CommRingCat.of K))) {Y : Scheme.{u}}
    (f : geometricFibre X K ⟶ Y) :
    ∃! f₀ : X.left ⟶ Y, pullback.fst X.hom (fieldMap K K) ≫ f₀ = f := by
  refine existsUnique_fst_comp_eq_of_forall_galoisSchemeOperator_comp_eq f fun σ ↦ ?_
  have hσ : σ = 1 := AlgEquiv.ext fun x ↦ by simpa using σ.commutes x
  rw [hσ, galoisSchemeOperator_one, Category.id_comp]

-- The statements hold in every universe, here for fields in `Type 1`.
example {k K : Type 1} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (X : Over (Spec (CommRingCat.of k))) {Y : Scheme.{1}} (f : geometricFibre X K ⟶ Y)
    (hf : ∀ σ : K ≃ₐ[k] K, galoisSchemeOperator X K σ ≫ f = f) :
    ∃! f₀ : X.left ⟶ Y, pullback.fst X.hom (fieldMap k K) ≫ f₀ = f :=
  existsUnique_fst_comp_eq_of_forall_galoisSchemeOperator_comp_eq f hf

end MathlibExtTest.AlgebraicGeometry.GaloisDescent
