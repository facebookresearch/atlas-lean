/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.CochainTwoColumnMappingCocone
public import Mathlib.Algebra.Homology.Embedding.Restriction
import Mathlib.Tactic

/-! # Integer translations of the two-column band -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex

/-- Translation of integer cochain indices, preserving the original differentials. -/
def twoColumnTranslationEmbedding (p : ℤ) : ComplexShape.Embedding (.up ℤ) (.up ℤ) :=
  ComplexShape.Embedding.mk' (.up ℤ) (.up ℤ) (fun n : ℤ => n - p)
    (by
      intro i j h
      change i - p = j - p at h
      omega)
    (by
      intro i j
      change (i + 1 = j) ↔ (i - p + 1 = j - p)
      omega)

instance (p : ℤ) : (twoColumnTranslationEmbedding p).IsRelIff := by
  dsimp only [twoColumnTranslationEmbedding]
  infer_instance

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {K L : CochainComplex C ℤ} (f : K ⟶ L)

/-- The same two-column matrix at an arbitrary integer total-degree offset. -/
def translatedTwoColumnBand (p : ℤ) : CochainComplex C ℤ :=
  ((twoColumnTranslationEmbedding p).restrictionFunctor C).obj (twoColumnBand f)

/-- Integer translation preserves the explicit native cone comparison. -/
def translatedTwoColumnMappingCoconeIso (p : ℤ) :
    translatedTwoColumnBand f p ≅
      ((twoColumnTranslationEmbedding p).restrictionFunctor C).obj (mappingCocone f) :=
  ((twoColumnTranslationEmbedding p).restrictionFunctor C).mapIso (twoColumnMappingCoconeIso f)

end CochainComplex
