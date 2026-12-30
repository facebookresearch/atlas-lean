/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic

/-!
# Restricting a spectral sequence to later pages

A later starting index gives a spectral sequence with the same pages and
successor isomorphisms above that index. Restricting the components of a
morphism defines the corresponding functor.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory.SpectralSequence

variable {C : Type*} [Category* C] [Abelian C] {κ : Type*}
  {c : ℤ → ComplexShape κ} {r₀ r₁ : ℤ}

/-- Restriction retains the original pages and successor homology isomorphisms. -/
@[simps]
def restrictStart (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) :
    SpectralSequence C c r₁ where
  page r hr := E.page r (h.trans hr)
  iso r r' pq hrr' hr := E.iso r r' pq hrr' (h.trans hr)

/-- A spectral-sequence morphism restricts through its original page morphisms. -/
@[simps]
def restrictStartMap {E E' : SpectralSequence C c r₀} (f : E ⟶ E') (h : r₀ ≤ r₁) :
    E.restrictStart h ⟶ E'.restrictStart h where
  hom r hr := f.hom r (h.trans hr)
  comm r r' pq hrr' hr := f.comm r r' pq hrr' (h.trans hr)

/-- Starting-page restriction preserves the original identity and composition laws. -/
def restrictStartFunctor (h : r₀ ≤ r₁) :
    SpectralSequence C c r₀ ⥤ SpectralSequence C c r₁ where
  obj E := E.restrictStart h
  map f := restrictStartMap f h
  map_id E := by ext r hr; rfl
  map_comp f g := by ext r hr; rfl

end CategoryTheory.SpectralSequence
