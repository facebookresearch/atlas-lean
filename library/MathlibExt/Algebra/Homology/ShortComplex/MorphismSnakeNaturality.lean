/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MorphismSnake

/-!
# Naturality of ordinary row-morphism defects

A commuting square between two morphisms of exact rows induces maps of their
canonical kernel and cokernel rows. These maps, together with the two original
row maps, form a morphism of native Snake diagrams. The connecting square and
six-term sequence map are therefore the native naturality constructions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S₀ S₁ T₀ T₁ : ShortComplex C}
variable (φ : S₀ ⟶ S₁) (ψ : T₀ ⟶ T₁)
variable (hS₀ : S₀.Exact) (hS₁ : S₁.Exact) (hT₀ : T₀.Exact) (hT₁ : T₁.Exact)
variable [Epi S₀.g] [Mono S₁.f] [Epi T₀.g] [Mono T₁.f]
variable (u : S₀ ⟶ T₀) (v : S₁ ⟶ T₁) (w : φ ≫ v = u ≫ ψ)

/-- A commuting square of ordinary row morphisms induces the canonical Snake map.
Its outer row maps are the native maps of kernels and cokernels; the inner maps
are exactly the two given row maps. -/
def morphismSnakeMap :
    morphismSnakeInput φ hS₀ hS₁ ⟶ morphismSnakeInput ψ hT₀ hT₁ where
  f₀ := kernel.map φ ψ u v w
  f₁ := u
  f₂ := v
  f₃ := cokernel.map φ ψ u v w
  comm₀₁ := by simp only [kernel.map, kernel.lift_ι]
  comm₁₂ := w.symm
  comm₂₃ := by simp only [cokernel.map, cokernel.π_desc]

/-- The kernel-row map is specified by its native inclusion characteristic. -/
@[reassoc] theorem morphismSnakeMap_kernel_ι :
    (morphismSnakeMap φ ψ hS₀ hS₁ hT₀ hT₁ u v w).f₀ ≫ kernel.ι ψ =
      kernel.ι φ ≫ u := by
  simp only [morphismSnakeMap, kernel.map, kernel.lift_ι]

/-- The cokernel-row map is specified by its native projection characteristic. -/
@[reassoc] theorem morphismSnakeMap_cokernel_π :
    cokernel.π φ ≫ (morphismSnakeMap φ ψ hS₀ hS₁ hT₀ hT₁ u v w).f₃ =
      v ≫ cokernel.π ψ := by
  simp only [morphismSnakeMap, cokernel.map, cokernel.π_desc]

/-- The original source-row map is retained by the canonical Snake square. -/
@[simp] theorem morphismSnakeMap_f₁ :
    (morphismSnakeMap φ ψ hS₀ hS₁ hT₀ hT₁ u v w).f₁ = u := rfl

/-- The original target-row map is retained by the canonical Snake square. -/
@[simp] theorem morphismSnakeMap_f₂ :
    (morphismSnakeMap φ ψ hS₀ hS₁ hT₀ hT₁ u v w).f₂ = v := rfl

/-- Connecting maps commute with the third kernel-component and first cokernel-component maps. -/
@[reassoc] theorem morphismSnakeδ_naturality :
    morphismSnakeδ φ hS₀ hS₁ ≫ (cokernel.map φ ψ u v w).τ₁ =
      (kernel.map φ ψ u v w).τ₃ ≫ morphismSnakeδ ψ hT₀ hT₁ :=
  SnakeInput.naturality_δ (morphismSnakeMap φ ψ hS₀ hS₁ hT₀ hT₁ u v w)

/-- A commuting square gives the native map of exact six-term defect sequences. -/
def morphismSnakeSequenceMap :
    morphismSnakeSequence φ hS₀ hS₁ ⟶ morphismSnakeSequence ψ hT₀ hT₁ :=
  SnakeInput.composableArrowsFunctor.map
    (morphismSnakeMap φ ψ hS₀ hS₁ hT₀ hT₁ u v w)

/-- The connecting square can be written with the original kernel and cokernel row maps. -/
@[reassoc] theorem morphismSnakeδ_naturality_rows :
    morphismSnakeδ φ hS₀ hS₁ ≫
        (morphismSnakeMap φ ψ hS₀ hS₁ hT₀ hT₁ u v w).f₃.τ₁ =
      (morphismSnakeMap φ ψ hS₀ hS₁ hT₀ hT₁ u v w).f₀.τ₃ ≫
        morphismSnakeδ ψ hT₀ hT₁ :=
  SnakeInput.naturality_δ (morphismSnakeMap φ ψ hS₀ hS₁ hT₀ hT₁ u v w)

end CategoryTheory.ShortComplex
