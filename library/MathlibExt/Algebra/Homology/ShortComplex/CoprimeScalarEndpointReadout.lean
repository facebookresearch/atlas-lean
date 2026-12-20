/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarNaturality
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Faithful original endpoint readout for coprime exact rows

The computed splitting expresses every original middle row map as the sum of
its first and third components through the original inclusions and computed
sections. Hence the two original endpoint maps determine the whole row map.
This gives a sharp contrast with nonsplit rows whose zero endpoint coefficient
actions can retain a nonzero middle action.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
variable (n m a b : ℤ)
variable (hnS : n • 𝟙 S.X₁ = 0) (hnT : n • 𝟙 T.X₁ = 0)
variable (hmS : m • 𝟙 S.X₃ = 0) (hmT : m • 𝟙 T.X₃ = 0)

/-- Every original middle row map is its actual first-plus-third summand decomposition. -/
theorem coprimeScalarRowHom_middle_decomposition (hbez : a * n + b * m = 1)
    (φ : S ⟶ T) :
    φ.τ₂ = (coprimeScalarSplitting S hS n m a b hnS hmS hbez).r ≫
        (φ.τ₁ ≫ T.f) + S.g ≫
          (φ.τ₃ ≫ (coprimeScalarSplitting T hT n m a b hnT hmT hbez).s) := by
  let σ := coprimeScalarSplitting S hS n m a b hnS hmS hbez
  let τ := coprimeScalarSplitting T hT n m a b hnT hmT hbez
  change φ.τ₂ = σ.r ≫ (φ.τ₁ ≫ T.f) + S.g ≫ (φ.τ₃ ≫ τ.s)
  calc
    φ.τ₂ = 𝟙 S.X₂ ≫ φ.τ₂ := (Category.id_comp _).symm
    _ = (σ.r ≫ S.f + S.g ≫ σ.s) ≫ φ.τ₂ := by rw [σ.id]
    _ = σ.r ≫ (S.f ≫ φ.τ₂) + S.g ≫ (σ.s ≫ φ.τ₂) := by
      rw [Preadditive.add_comp, Category.assoc, Category.assoc]
    _ = σ.r ≫ (φ.τ₁ ≫ T.f) + S.g ≫ (φ.τ₃ ≫ τ.s) := by
      rw [← φ.comm₁₂,
        ← coprimeScalarSplitting_s_naturality hS hT φ n m a b hnS hnT hmS hmT hbez]

/-- The two original endpoint components identify every map between coprime exact rows. -/
theorem coprimeScalarRowHom_endpoint_ext (hbez : a * n + b * m = 1)
    (φ ψ : S ⟶ T) (h₁ : φ.τ₁ = ψ.τ₁) (h₃ : φ.τ₃ = ψ.τ₃) : φ = ψ := by
  apply ShortComplex.hom_ext
  · exact h₁
  · rw [coprimeScalarRowHom_middle_decomposition hS hT n m a b hnS hnT hmS hmT hbez φ,
      coprimeScalarRowHom_middle_decomposition hS hT n m a b hnS hnT hmS hmT hbez ψ,
      h₁, h₃]
  · exact h₃

/-- Zero original endpoint components force the actual whole row coefficient map to vanish. -/
theorem coprimeScalarRowHom_eq_zero_of_endpoints (hbez : a * n + b * m = 1)
    (φ : S ⟶ T) (h₁ : φ.τ₁ = 0) (h₃ : φ.τ₃ = 0) : φ = 0 :=
  coprimeScalarRowHom_endpoint_ext hS hT n m a b hnS hnT hmS hmT hbez φ 0 h₁ h₃

/-- Zero original endpoint components force the original middle coefficient map to vanish. -/
theorem coprimeScalarRowHom_middle_zero_of_endpoints (hbez : a * n + b * m = 1)
    (φ : S ⟶ T) (h₁ : φ.τ₁ = 0) (h₃ : φ.τ₃ = 0) : φ.τ₂ = 0 := by
  have h := coprimeScalarRowHom_eq_zero_of_endpoints hS hT n m a b hnS hnT hmS hmT
    hbez φ h₁ h₃
  exact congrArg (fun f : S ⟶ T => f.τ₂) h

end CategoryTheory.ShortComplex
