/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralObjectMapNaturality
public import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence

/-! # The original E-map characteristics of native right homology data -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {C ι : Type*} [Category* C] [Abelian C] [Preorder ι]
  {X Y : SpectralObject C ι} (φ : X ⟶ Y)

/-- A spectral-object morphism preserves the original right-enlarging opcycle projection. -/
theorem Hom.rightEnlargement_naturality
    (i₀ i₁ i₂ i₃ i₃' : ι) (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂)
    (h₂₃ : i₂ ≤ i₃) (h₃₃' : i₃ ≤ i₃') (n₀ n₁ n₂ : ℤ)
    (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    X.mapFourδ₄Toδ₃' i₀ i₁ i₂ i₃ i₃' h₀₁ h₁₂ h₂₃ h₃₃' n₀ n₁ n₂ hn₁ hn₂ ≫
        Hom.EMap φ (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE (h₂₃.trans h₃₃'))
          n₀ n₁ n₂ hn₁ hn₂ =
      Hom.EMap φ (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃) n₀ n₁ n₂ hn₁ hn₂ ≫
        Y.mapFourδ₄Toδ₃' i₀ i₁ i₂ i₃ i₃' h₀₁ h₁₂ h₂₃ h₃₃' n₀ n₁ n₂ hn₁ hn₂ := by
  simpa only [mapFourδ₄Toδ₃'] using
    Hom.map_EMap φ (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
      (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE (h₂₃.trans h₃₃'))
      (fourδ₄Toδ₃' i₀ i₁ i₂ i₃ i₃' h₀₁ h₁₂ h₂₃ h₃₃') n₀ n₁ n₂ hn₁ hn₂

/-- The original left-enlarging right-homology inclusion is natural at the
already enlarged right endpoint. -/
theorem Hom.rightHomologyInclusion_naturality
    (i₀' i₀ i₁ i₂ i₃' : ι) (h₀₀' : i₀' ≤ i₀) (h₀₁ : i₀ ≤ i₁)
    (h₁₂ : i₁ ≤ i₂) (h₂₃' : i₂ ≤ i₃') (n₀ n₁ n₂ : ℤ)
    (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    Hom.EMap φ (homOfLE (h₀₀'.trans h₀₁)) (homOfLE h₁₂) (homOfLE h₂₃')
        n₀ n₁ n₂ hn₁ hn₂ ≫
        Y.mapFourδ₁Toδ₀' i₀' i₀ i₁ i₂ i₃' h₀₀' h₀₁ h₁₂ h₂₃' n₀ n₁ n₂ hn₁ hn₂ =
      X.mapFourδ₁Toδ₀' i₀' i₀ i₁ i₂ i₃' h₀₀' h₀₁ h₁₂ h₂₃' n₀ n₁ n₂ hn₁ hn₂ ≫
        Hom.EMap φ (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃') n₀ n₁ n₂ hn₁ hn₂ := by
  simpa only [mapFourδ₁Toδ₀'] using
    (Hom.map_EMap φ (homOfLE (h₀₀'.trans h₀₁)) (homOfLE h₁₂) (homOfLE h₂₃')
      (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃')
      (fourδ₁Toδ₀' i₀' i₀ i₁ i₂ i₃' h₀₀' h₀₁ h₁₂ h₂₃') n₀ n₁ n₂ hn₁ hn₂).symm

end CategoryTheory.Abelian.SpectralObject
