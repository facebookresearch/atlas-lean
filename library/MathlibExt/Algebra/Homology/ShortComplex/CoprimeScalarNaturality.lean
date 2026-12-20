/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarSplitting

/-!
# Naturality of exact splittings with coprime endpoint supports

The original row squares force the computed cokernel descent and kernel lift to
commute with row maps. The same integer coefficients therefore give natural
sections and retractions. Only actual short exactness and the endpoint
annihilators enter the construction.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
variable (φ : S ⟶ T) (n m a b : ℤ)
variable (hnS : n • 𝟙 S.X₁ = 0) (hnT : n • 𝟙 T.X₁ = 0)
variable (hmS : m • 𝟙 S.X₃ = 0) (hmT : m • 𝟙 T.X₃ = 0)

/-- The section bases commute with the original third and middle component maps. -/
@[reassoc] theorem coprimeScalarSectionBase_naturality :
    φ.τ₃ ≫ coprimeScalarSectionBase T hT n hnT =
      coprimeScalarSectionBase S hS n hnS ≫ φ.τ₂ := by
  letI := hS.epi_g
  apply (cancel_epi S.g).1
  calc
    S.g ≫ (φ.τ₃ ≫ coprimeScalarSectionBase T hT n hnT) =
        (S.g ≫ φ.τ₃) ≫ coprimeScalarSectionBase T hT n hnT :=
      (Category.assoc _ _ _).symm
    _ = (φ.τ₂ ≫ T.g) ≫ coprimeScalarSectionBase T hT n hnT := by
      rw [← φ.comm₂₃]
    _ = φ.τ₂ ≫ (T.g ≫ coprimeScalarSectionBase T hT n hnT) :=
      Category.assoc _ _ _
    _ = φ.τ₂ ≫ (n • 𝟙 T.X₂) := by rw [coprimeScalarSectionBase_g]
    _ = n • φ.τ₂ := by
      simp only [Preadditive.comp_zsmul, Category.comp_id]
    _ = (n • 𝟙 S.X₂) ≫ φ.τ₂ := by
      simp only [Preadditive.zsmul_comp, Category.id_comp]
    _ = (S.g ≫ coprimeScalarSectionBase S hS n hnS) ≫ φ.τ₂ := by
      rw [coprimeScalarSectionBase_g]
    _ = S.g ≫ (coprimeScalarSectionBase S hS n hnS ≫ φ.τ₂) :=
      Category.assoc _ _ _

/-- The retraction bases commute with the original middle and first component maps. -/
@[reassoc] theorem coprimeScalarRetractionBase_naturality :
    φ.τ₂ ≫ coprimeScalarRetractionBase T hT m hmT =
      coprimeScalarRetractionBase S hS m hmS ≫ φ.τ₁ := by
  letI := hT.mono_f
  apply (cancel_mono T.f).1
  calc
    (φ.τ₂ ≫ coprimeScalarRetractionBase T hT m hmT) ≫ T.f =
        φ.τ₂ ≫ (coprimeScalarRetractionBase T hT m hmT ≫ T.f) :=
      Category.assoc _ _ _
    _ = φ.τ₂ ≫ (m • 𝟙 T.X₂) := by rw [coprimeScalarRetractionBase_f]
    _ = m • φ.τ₂ := by
      simp only [Preadditive.comp_zsmul, Category.comp_id]
    _ = (m • 𝟙 S.X₂) ≫ φ.τ₂ := by
      simp only [Preadditive.zsmul_comp, Category.id_comp]
    _ = (coprimeScalarRetractionBase S hS m hmS ≫ S.f) ≫ φ.τ₂ := by
      rw [coprimeScalarRetractionBase_f]
    _ = coprimeScalarRetractionBase S hS m hmS ≫ (S.f ≫ φ.τ₂) :=
      Category.assoc _ _ _
    _ = coprimeScalarRetractionBase S hS m hmS ≫ (φ.τ₁ ≫ T.f) := by
      rw [← φ.comm₁₂]
    _ = (coprimeScalarRetractionBase S hS m hmS ≫ φ.τ₁) ≫ T.f :=
      (Category.assoc _ _ _).symm

/-- The computed sections are natural for every original short exact row map. -/
@[reassoc] theorem coprimeScalarSplitting_s_naturality (hbez : a * n + b * m = 1) :
    φ.τ₃ ≫ (coprimeScalarSplitting T hT n m a b hnT hmT hbez).s =
      (coprimeScalarSplitting S hS n m a b hnS hmS hbez).s ≫ φ.τ₂ := by
  simp only [coprimeScalarSplitting_s, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, coprimeScalarSectionBase_naturality hS hT φ n hnS hnT]

/-- The computed retractions are natural for every original short exact row map. -/
@[reassoc] theorem coprimeScalarSplitting_r_naturality (hbez : a * n + b * m = 1) :
    φ.τ₂ ≫ (coprimeScalarSplitting T hT n m a b hnT hmT hbez).r =
      (coprimeScalarSplitting S hS n m a b hnS hmS hbez).r ≫ φ.τ₁ := by
  simp only [coprimeScalarSplitting_r, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, coprimeScalarRetractionBase_naturality hS hT φ m hmS hmT]

end CategoryTheory.ShortComplex
