/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic

/-!
# Restriction of spectral sequences to later starting pages

Let `C` be abelian, `c` an arbitrary family of page shapes, and `r₀ ≤ r₁`. Restriction
retains each page `r ≥ r₁` and its successor homology comparison. It is functorial in
spectral-sequence maps and has canonical natural isomorphisms for unchanged starts,
successive restrictions and retained-page evaluation. Object, morphism and page-index
universes are independent. The page-bound hypotheses are auto-parameters, as in Mathlib.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory

universe u v w

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ r₁ r₂ : ℤ}

/-- For `r₀ ≤ r₁`, retain the pages and successor comparisons of `S` from `r₁` onwards. -/
def truncate (S : SpectralSequence C c r₀) (r₁ : ℤ) (h : r₀ ≤ r₁ := by lia) :
    SpectralSequence C c r₁ where
  page r hr := S.page r (h.trans hr)
  iso r r' x hrr' hr := S.iso r r' x hrr' (h.trans hr)

/-- Restriction retains the original page complex at every `r ≥ r₁`. -/
@[simp]
theorem truncate_page (S : SpectralSequence C c r₀) (h : r₀ ≤ r₁)
    (r : ℤ) (hr : r₁ ≤ r) :
    (S.truncate r₁ h).page r hr = S.page r (h.trans hr) := rfl

/-- Restriction retains the original successor comparison when `r + 1 = r'`. -/
@[simp]
theorem truncate_iso (S : SpectralSequence C c r₀) (h : r₀ ≤ r₁)
    (r r' : ℤ) (x : κ) (hrr' : r + 1 = r') (hr : r₁ ≤ r) :
    (S.truncate r₁ h).iso r r' x hrr' hr = S.iso r r' x hrr' (h.trans hr) := rfl

/-- For `r₀ ≤ r₁`, restrict a spectral-sequence morphism to the retained pages. -/
def truncateMap {S T : SpectralSequence C c r₀} (α : S ⟶ T) (r₁ : ℤ)
    (h : r₀ ≤ r₁ := by lia) : S.truncate r₁ h ⟶ T.truncate r₁ h where
  hom r hr := α.hom r (h.trans hr)
  comm r r' x hrr' hr := α.comm r r' x hrr' (h.trans hr)

/-- The page map of `truncateMap` is the original map at each retained page. -/
@[simp]
theorem truncateMap_hom {S T : SpectralSequence C c r₀} (α : S ⟶ T)
    (h : r₀ ≤ r₁) (r : ℤ) (hr : r₁ ≤ r) :
    (truncateMap α r₁ h).hom r hr = α.hom r (h.trans hr) := rfl

/-- Restricting an identity gives the identity of the restricted sequence. -/
@[simp]
theorem truncateMap_id (S : SpectralSequence C c r₀) (h : r₀ ≤ r₁) :
    truncateMap (𝟙 S) r₁ h = 𝟙 (S.truncate r₁ h) := by
  apply hom_ext
  intro r hr
  rfl

/-- Restriction commutes with composition of spectral-sequence maps. -/
@[simp]
theorem truncateMap_comp {S T U : SpectralSequence C c r₀}
    (α : S ⟶ T) (β : T ⟶ U) (h : r₀ ≤ r₁) :
    truncateMap (α ≫ β) r₁ h = truncateMap α r₁ h ≫ truncateMap β r₁ h := by
  apply hom_ext
  intro r hr
  rfl

/-- Restriction at the original starting page retains the same sequence. -/
theorem truncate_refl (S : SpectralSequence C c r₀) : S.truncate r₀ = S := rfl

/-- For `r₀ ≤ r₁ ≤ r₂`, two successive restrictions equal direct restriction to `r₂`. -/
theorem truncate_trans (S : SpectralSequence C c r₀) (h₀₁ : r₀ ≤ r₁) (h₁₂ : r₁ ≤ r₂) :
    (S.truncate r₁ h₀₁).truncate r₂ h₁₂ = S.truncate r₂ (h₀₁.trans h₁₂) := rfl

/-- Restricting a map successively to `r₁` and `r₂` agrees with direct restriction. -/
theorem truncateMap_trans {S T : SpectralSequence C c r₀} (α : S ⟶ T)
    (h₀₁ : r₀ ≤ r₁) (h₁₂ : r₁ ≤ r₂) :
    truncateMap (truncateMap α r₁ h₀₁) r₂ h₁₂ = truncateMap α r₂ (h₀₁.trans h₁₂) := by
  apply hom_ext
  intro r hr
  rfl

variable (C c)

/-- The functor retaining the pages from `r₁`, under `r₀ ≤ r₁`. -/
def truncationFunctor (r₀ r₁ : ℤ) (h : r₀ ≤ r₁ := by lia) :
    SpectralSequence C c r₀ ⥤ SpectralSequence C c r₁ where
  obj S := S.truncate r₁ h
  map α := truncateMap α r₁ h
  map_id S := truncateMap_id S h
  map_comp α β := truncateMap_comp α β h

/-- The object of `truncationFunctor` is the restricted spectral sequence. -/
@[simp]
theorem truncationFunctor_obj (h : r₀ ≤ r₁) (S : SpectralSequence C c r₀) :
    (truncationFunctor C c r₀ r₁ h).obj S = S.truncate r₁ h := rfl

/-- The morphism of `truncationFunctor` is the restricted spectral-sequence map. -/
@[simp]
theorem truncationFunctor_map (h : r₀ ≤ r₁) {S T : SpectralSequence C c r₀} (α : S ⟶ T) :
    (truncationFunctor C c r₀ r₁ h).map α = truncateMap α r₁ h := rfl

/-- Restriction followed by evaluation at a retained page equals original page evaluation. -/
theorem truncationFunctor_pageFunctor (h : r₀ ≤ r₁) (r : ℤ) (hr : r₁ ≤ r) :
    truncationFunctor C c r₀ r₁ h ⋙ pageFunctor C c r₁ r hr =
      pageFunctor C c r₀ r (h.trans hr) := rfl

/-- Restriction at an unchanged starting page equals the identity functor. -/
theorem truncationFunctor_refl (r₀ : ℤ) : truncationFunctor C c r₀ r₀ (le_refl r₀) = 𝟭 _ := rfl

/-- Successive restriction functors equal direct restriction under `r₀ ≤ r₁ ≤ r₂`. -/
theorem truncationFunctor_trans (h₀₁ : r₀ ≤ r₁) (h₁₂ : r₁ ≤ r₂) :
    truncationFunctor C c r₀ r₁ h₀₁ ⋙ truncationFunctor C c r₁ r₂ h₁₂ =
      truncationFunctor C c r₀ r₂ (h₀₁.trans h₁₂) := rfl

/-- The canonical natural isomorphism between retained-page evaluations. -/
@[simps!]
def truncationFunctorPageIso (h : r₀ ≤ r₁) (r : ℤ) (hr : r₁ ≤ r) :
    truncationFunctor C c r₀ r₁ h ⋙ pageFunctor C c r₁ r hr ≅
      pageFunctor C c r₀ r (h.trans hr) := Iso.refl _

/-- The canonical natural isomorphism from unchanged-start restriction to the identity. -/
@[simps!]
def truncationFunctorReflIso (r₀ : ℤ) : truncationFunctor C c r₀ r₀ (le_refl r₀) ≅ 𝟭 _ := Iso.refl _

/-- The canonical natural isomorphism comparing successive and direct restrictions. -/
@[simps!]
def truncationFunctorTransIso (h₀₁ : r₀ ≤ r₁) (h₁₂ : r₁ ≤ r₂) :
    truncationFunctor C c r₀ r₁ h₀₁ ⋙ truncationFunctor C c r₁ r₂ h₁₂ ≅
      truncationFunctor C c r₀ r₂ (h₀₁.trans h₁₂) := Iso.refl _

end CategoryTheory.SpectralSequence
