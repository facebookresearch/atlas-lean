/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.RowMap

/-!
# The cofiber homology short exact row as an arrow functor

At a fixed integer degree, a chain-map arrow is sent to its homology
kernel-cokernel row. The endpoint quotient and kernel maps preserve
composition, and the middle component is the homology map of the cofiber
map. Thus identity and composition are actual identities of short-complex
morphisms, with the original order of the arrow squares.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y X' Y' X'' Y'' : ChainComplex C ℤ}
variable (φ : X ⟶ Y) (ψ : X' ⟶ Y') (χ : X'' ⟶ Y'')

/-- Identity arrow transport induces identity on the homology cokernel. -/
@[simp]
lemma cofiberHomologyCokernelMap_id (n : ℤ) :
    cofiberHomologyCokernelMap φ φ (𝟙 (Arrow.mk φ)) n = 𝟙 _ := by
  simp only [cofiberHomologyCokernelMap, homologyMap_id, cokernel.map_id]

/-- Identity arrow transport induces identity on the preceding homology kernel. -/
@[simp]
lemma cofiberHomologyKernelMap_id (n : ℤ) :
    cofiberHomologyKernelMap φ φ (𝟙 (Arrow.mk φ)) n = 𝟙 _ := by
  simp only [cofiberHomologyKernelMap, homologyMap_id, kernel.map_id]

/-- Cokernel transport preserves the composition of two arrow squares. -/
@[reassoc]
lemma cofiberHomologyCokernelMap_comp
    (α : Arrow.mk φ ⟶ Arrow.mk ψ) (β : Arrow.mk ψ ⟶ Arrow.mk χ) (n : ℤ) :
    cofiberHomologyCokernelMap φ χ (α ≫ β) n =
      cofiberHomologyCokernelMap φ ψ α n ≫ cofiberHomologyCokernelMap ψ χ β n := by
  apply (cancel_epi (cokernel.π (homologyMap φ n))).1
  simp only [cofiberHomologyCokernelMap, cokernel.map, Category.assoc,
    cokernel.π_desc, cokernel.π_desc_assoc, homologyMap_comp]

/-- Kernel transport preserves the composition of two arrow squares. -/
@[reassoc]
lemma cofiberHomologyKernelMap_comp
    (α : Arrow.mk φ ⟶ Arrow.mk ψ) (β : Arrow.mk ψ ⟶ Arrow.mk χ) (n : ℤ) :
    cofiberHomologyKernelMap φ χ (α ≫ β) n =
      cofiberHomologyKernelMap φ ψ α n ≫ cofiberHomologyKernelMap ψ χ β n := by
  apply (cancel_mono (kernel.ι (homologyMap χ (n - 1)))).1
  simp only [cofiberHomologyKernelMap, kernel.map, Category.assoc,
    kernel.lift_ι, kernel.lift_ι_assoc, homologyMap_comp]

/-- Identity transport is identity on all three terms of the cofiber homology row. -/
@[simp]
lemma cofiberHomologyKernelCokernelMap_id (n : ℤ) :
    cofiberHomologyKernelCokernelMap φ φ (𝟙 (Arrow.mk φ)) n = 𝟙 _ := by
  apply ShortComplex.hom_ext
  · simp only [cofiberHomologyKernelCokernelMap_τ₁, ShortComplex.id_τ₁,
      cofiberHomologyCokernelMap_id]
  · simp only [cofiberHomologyKernelCokernelMap_τ₂, ShortComplex.id_τ₂,
      cofiberSequenceMap_τ₂, homotopyCofiber.mapArrowHom_id, homologyMap_id]
  · simp only [cofiberHomologyKernelCokernelMap_τ₃, ShortComplex.id_τ₃,
      cofiberHomologyKernelMap_id]

/-- Composition of row morphisms is the row morphism of the composed arrow squares. -/
@[reassoc]
lemma cofiberHomologyKernelCokernelMap_comp
    (α : Arrow.mk φ ⟶ Arrow.mk ψ) (β : Arrow.mk ψ ⟶ Arrow.mk χ) (n : ℤ) :
    cofiberHomologyKernelCokernelMap φ χ (α ≫ β) n =
      cofiberHomologyKernelCokernelMap φ ψ α n ≫
        cofiberHomologyKernelCokernelMap ψ χ β n := by
  apply ShortComplex.hom_ext
  · simp only [cofiberHomologyKernelCokernelMap_τ₁, ShortComplex.comp_τ₁,
      cofiberHomologyCokernelMap_comp]
  · simp only [cofiberHomologyKernelCokernelMap_τ₂, ShortComplex.comp_τ₂,
      cofiberSequenceMap_τ₂, homotopyCofiber.mapArrowHom_comp, homologyMap_comp]
  · simp only [cofiberHomologyKernelCokernelMap_τ₃, ShortComplex.comp_τ₃,
      cofiberHomologyKernelMap_comp]

variable (C) (n : ℤ)

/-- At degree n, chain-map arrows form the canonical cofiber homology row functor.

Its objects are the constructed short exact rows. Its action on morphisms
uses the actual arrow square on the homology cokernel, cofiber and kernel. -/
def cofiberHomologyKernelCokernelFunctor : Arrow (ChainComplex C ℤ) ⥤ ShortComplex C where
  obj φ := cofiberHomologyKernelCokernelRow φ.hom n
  map {φ ψ} α := cofiberHomologyKernelCokernelMap φ.hom ψ.hom α n
  map_id φ := cofiberHomologyKernelCokernelMap_id φ.hom n
  map_comp {φ ψ χ} α β := cofiberHomologyKernelCokernelMap_comp φ.hom ψ.hom χ.hom α β n

/-- Every object of the row functor is short exact, with no hypothesis on its arrow. -/
lemma cofiberHomologyKernelCokernelFunctor_obj_shortExact
    (φ : Arrow (ChainComplex C ℤ)) :
    ((cofiberHomologyKernelCokernelFunctor C n).obj φ).ShortExact :=
  cofiberHomologyKernelCokernelRow_shortExact φ.hom n

end HomologicalComplex
