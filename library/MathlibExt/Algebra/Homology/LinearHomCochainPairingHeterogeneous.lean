/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Avocado
-/
module

public import MathlibExt.Algebra.Homology.LinearHomCochainPairingHeterogeneousEngine

/-!
# Associativity and units from compatible Hom pairing diagrams

Let R be a commutative ring and work with nonnegative chain complexes and
coefficient modules in ModuleCat R, with carriers in universe u. The Hom
cochain complex has degree n term Hom_R(K_n, M). Its pairings are induced
by chain maps into total tensor products and coefficient tensor pairings.

Associativity allows distinct intermediate and output objects. With
c : Kᵣ → Kₗ and a : Mₗ → Mᵣ, the chain maps satisfy
α ∘ (Δ₁₂ ⊗ id) ∘ Δₗ ∘ c = (id ⊗ Δ₂₃) ∘ Δᵣ, and the coefficient maps satisfy
a ∘ μₗ ∘ (μ₁₂ ⊗ id) = μᵣ ∘ (id ⊗ μ₂₃) ∘ α.
These two equations imply associativity of the Hom cochain pairings after
precomposition by c, postcomposition by a, and the identification
(p + q) + r = p + (q + r).

For a chain map ε : Kᵤ → R[0] and a coefficient map e : R → U, the
degree-zero cochain e ∘ ε₀ is a left or right unit when the corresponding
chain counit and coefficient unit diagrams commute. The resulting identities
use the tensor unitors and identify 0 + q = q or p + 0 = p.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

universe u

namespace HomologicalComplex

open LinearHomCochainPairingHeterogeneous

variable (R : Type u) [CommRing R]

theorem linearHomCochainPair_associativity_of_diagrams
    {K₁ K₂ K₃ K₁₂ K₂₃ Kₗ Kᵣ :
      ChainComplex (ModuleCat.{u} R) ℕ}
    {M₁ M₂ M₃ M₁₂ M₂₃ Mₗ Mᵣ : ModuleCat.{u} R}
    (Δ₁₂ : K₁₂ ⟶ K₁ ⊗ K₂) (Δₗ : Kₗ ⟶ K₁₂ ⊗ K₃)
    (Δ₂₃ : K₂₃ ⟶ K₂ ⊗ K₃) (Δᵣ : Kᵣ ⟶ K₁ ⊗ K₂₃)
    (c : Kᵣ ⟶ Kₗ)
    (μ₁₂ : M₁ ⊗ M₂ ⟶ M₁₂) (μₗ : M₁₂ ⊗ M₃ ⟶ Mₗ)
    (μ₂₃ : M₂ ⊗ M₃ ⟶ M₂₃) (μᵣ : M₁ ⊗ M₂₃ ⟶ Mᵣ)
    (a : Mₗ ⟶ Mᵣ)
    (hΔ : c ≫ Δₗ ≫ (Δ₁₂ ▷ K₃) ≫ (α_ K₁ K₂ K₃).hom =
      Δᵣ ≫ (K₁ ◁ Δ₂₃))
    (hμ : (μ₁₂ ▷ M₃) ≫ μₗ ≫ a =
      (α_ M₁ M₂ M₃).hom ≫ (M₁ ◁ μ₂₃) ≫ μᵣ)
    (p q r : ℕ) :
    ((linearHomCochainGradedPairing R Δ₁₂ μ₁₂).pair p q ⊗ₘ
        𝟙 ((linearHomCochainComplex R K₃ M₃).X r)) ≫
      (linearHomCochainGradedPairing R Δₗ μₗ).pair (p + q) r ≫
      (linearHomCochainComparison R c a).f ((p + q) + r) ≫
      ((linearHomCochainComplex R Kᵣ Mᵣ).XIsoOfEq
        (Nat.add_assoc p q r)).hom =
    (α_ ((linearHomCochainComplex R K₁ M₁).X p)
      ((linearHomCochainComplex R K₂ M₂).X q)
      ((linearHomCochainComplex R K₃ M₃).X r)).hom ≫
      (𝟙 ((linearHomCochainComplex R K₁ M₁).X p) ⊗ₘ
        (linearHomCochainGradedPairing R Δ₂₃ μ₂₃).pair q r) ≫
      (linearHomCochainGradedPairing R Δᵣ μᵣ).pair p (q + r) := by
  exact linearYonedaCochainPair_associativity_of_diagrams R (ModuleCat.{u} R)
    Δ₁₂ Δₗ Δ₂₃ Δᵣ c μ₁₂ μₗ μ₂₃ μᵣ a hΔ hμ p q r


theorem linearHomCochainPair_left_unit_of_diagrams
    {Kᵤ K Kₗ : ChainComplex (ModuleCat.{u} R) ℕ}
    {U M L : ModuleCat.{u} R}
    (Δ : Kₗ ⟶ Kᵤ ⊗ K)
    (ε : Kᵤ ⟶ 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ))
    (c : K ⟶ Kₗ)
    (e : 𝟙_ (ModuleCat.{u} R) ⟶ U) (μ : U ⊗ M ⟶ L) (a : L ⟶ M)
    (hΔ : c ≫ Δ ≫ (ε ▷ K) ≫ (λ_ K).hom = 𝟙 K)
    (hμ : (e ▷ M) ≫ μ ≫ a = (λ_ M).hom)
    (q : ℕ) :
    (linearHomCochainUnitOfCounitHom R Kᵤ ε U e ▷
        (linearHomCochainComplex R K M).X q) ≫
      (linearHomCochainGradedPairing R Δ μ).pair 0 q ≫
      (linearHomCochainComparison R c a).f (0 + q) ≫
      ((linearHomCochainComplex R K M).XIsoOfEq (Nat.zero_add q)).hom =
    (λ_ ((linearHomCochainComplex R K M).X q)).hom := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro r φ
  change R at r
  change (((linearHomCochainComplex R K M).XIsoOfEq
      (Nat.zero_add q)).hom).hom
        (((linearHomCochainComparison R c a).f (0 + q)).hom
          (((linearHomCochainGradedPairing R Δ μ).pair 0 q).hom
            ((r • linearHomCochainUnitOfCounit R Kᵤ ε U e) ⊗ₜ[R] φ))) =
    r • φ
  rw [← TensorProduct.smul_tmul']
  rw [map_smul, map_smul, map_smul]
  rw [linearHomCochainPair_left_unit_apply R Δ ε c e μ a hΔ hμ q φ]


theorem linearHomCochainPair_right_unit_of_diagrams
    {K Kᵤ Kₗ : ChainComplex (ModuleCat.{u} R) ℕ}
    {M U L : ModuleCat.{u} R}
    (Δ : Kₗ ⟶ K ⊗ Kᵤ)
    (ε : Kᵤ ⟶ 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ))
    (c : K ⟶ Kₗ)
    (e : 𝟙_ (ModuleCat.{u} R) ⟶ U) (μ : M ⊗ U ⟶ L) (a : L ⟶ M)
    (hΔ : c ≫ Δ ≫ (K ◁ ε) ≫ (ρ_ K).hom = 𝟙 K)
    (hμ : (M ◁ e) ≫ μ ≫ a = (ρ_ M).hom)
    (p : ℕ) :
    ((linearHomCochainComplex R K M).X p ◁
        linearHomCochainUnitOfCounitHom R Kᵤ ε U e) ≫
      (linearHomCochainGradedPairing R Δ μ).pair p 0 ≫
      (linearHomCochainComparison R c a).f (p + 0) ≫
      ((linearHomCochainComplex R K M).XIsoOfEq (Nat.add_zero p)).hom =
    (ρ_ ((linearHomCochainComplex R K M).X p)).hom := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro φ r
  change R at r
  change (((linearHomCochainComplex R K M).XIsoOfEq
      (Nat.add_zero p)).hom).hom
        (((linearHomCochainComparison R c a).f (p + 0)).hom
          (((linearHomCochainGradedPairing R Δ μ).pair p 0).hom
            (φ ⊗ₜ[R] (r • linearHomCochainUnitOfCounit R Kᵤ ε U e)))) =
    r • φ
  rw [TensorProduct.tmul_smul]
  rw [map_smul, map_smul, map_smul]
  rw [linearHomCochainPair_right_unit_apply R Δ ε c e μ a hΔ hμ p φ]


end HomologicalComplex
