/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Middle homology comparisons for arbitrary complex shapes

For a morphism between short exact sequences of complexes, conditions on
the outer homology maps at the same and adjacent degrees imply monicity,
epicity, or invertibility of the middle homology map. The comparisons
cover indices with a missing neighbour. If both outer complex maps are
quasi-isomorphisms, then the middle complex map is a quasi-isomorphism.
-/

@[expose] public section

open CategoryTheory ComposableArrows Abelian

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {S₁ S₂ : ShortComplex (HomologicalComplex C c)}
  (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)

namespace HomologicalComplex.HomologySequence

include hS₁ hS₂

/-- Let C be abelian, c a complex shape, and φ : S₁ ⟶ S₂ a morphism
between short exact sequences of complexes. At i, suppose H_i(φ.τ₁) and
H_i(φ.τ₃) are monic, and H_j(φ.τ₃) is epic for every j with c.Rel j i.
Then H_i(φ.τ₂) is monic. The statement includes indices with no incoming neighbour.
-/
lemma mono_homologyMap_τ₂ (i : ι)
    (h₁ : Mono (homologyMap φ.τ₁ i))
    (h₃ : Mono (homologyMap φ.τ₃ i))
    (h₀ : ∀ j, c.Rel j i → Epi (homologyMap φ.τ₃ j)) :
    Mono (homologyMap φ.τ₂ i) := by
  classical
  by_cases hi : ∃ j, c.Rel j i
  · obtain ⟨j, hji⟩ := hi
    apply mono_of_epi_of_mono_of_mono
      ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS₁ hS₂ j i hji))
    · exact (composableArrows₅_exact hS₁ j i hji).δ₀.δ₀
    · exact (composableArrows₅_exact hS₂ j i hji).δ₀.δ₀
    · exact h₀ j hji
    · exact h₁
    · exact h₃
  · letI : Mono S₂.f := hS₂.mono_f
    apply mono_of_mono_of_mono_of_mono (mapComposableArrows₂ φ i)
      (composableArrows₂_exact hS₁ i)
    · exact mono_homologyMap_of_mono_of_not_rel S₂.f i (by simpa using hi)
    · exact h₁
    · exact h₃

/-- Let C be abelian, c a complex shape, and φ : S₁ ⟶ S₂ a morphism
between short exact sequences of complexes. At i, suppose H_i(φ.τ₁) and
H_i(φ.τ₃) are epic, and H_j(φ.τ₁) is monic for every j with c.Rel i j.
Then H_i(φ.τ₂) is epic. The statement includes indices with no outgoing neighbour.
-/
lemma epi_homologyMap_τ₂ (i : ι)
    (h₁ : Epi (homologyMap φ.τ₁ i))
    (h₃ : Epi (homologyMap φ.τ₃ i))
    (h₄ : ∀ j, c.Rel i j → Mono (homologyMap φ.τ₁ j)) :
    Epi (homologyMap φ.τ₂ i) := by
  classical
  by_cases hi : ∃ j, c.Rel i j
  · obtain ⟨j, hij⟩ := hi
    apply epi_of_epi_of_epi_of_mono
      ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS₁ hS₂ i j hij))
    · exact (composableArrows₅_exact hS₁ i j hij).δlast.δlast
    · exact (composableArrows₅_exact hS₂ i j hij).δlast.δlast
    · exact h₁
    · exact h₃
    · exact h₄ j hij
  · letI : Epi S₁.g := hS₁.epi_g
    apply epi_of_epi_of_epi_of_epi (mapComposableArrows₂ φ i)
      (composableArrows₂_exact hS₂ i)
    · exact epi_homologyMap_of_epi_of_not_rel S₁.g i (by simpa using hi)
    · exact h₁
    · exact h₃

/-- Let C be abelian, c a complex shape, and φ : S₁ ⟶ S₂ a morphism
between short exact sequences of complexes. At i, suppose H_i(φ.τ₁) and
H_i(φ.τ₃) are isomorphisms, H_j(φ.τ₃) is epic whenever c.Rel j i,
and H_j(φ.τ₁) is monic whenever c.Rel i j. Then H_i(φ.τ₂) is an isomorphism.
-/
lemma isIso_homologyMap_τ₂ (i : ι)
    (h₁ : IsIso (homologyMap φ.τ₁ i))
    (h₃ : IsIso (homologyMap φ.τ₃ i))
    (h₀ : ∀ j, c.Rel j i → Epi (homologyMap φ.τ₃ j))
    (h₄ : ∀ j, c.Rel i j → Mono (homologyMap φ.τ₁ j)) :
    IsIso (homologyMap φ.τ₂ i) := by
  letI : IsIso (homologyMap φ.τ₁ i) := h₁
  letI : IsIso (homologyMap φ.τ₃ i) := h₃
  letI : Mono (homologyMap φ.τ₂ i) :=
    mono_homologyMap_τ₂ φ hS₁ hS₂ i inferInstance inferInstance h₀
  letI : Epi (homologyMap φ.τ₂ i) :=
    epi_homologyMap_τ₂ φ hS₁ hS₂ i inferInstance inferInstance h₄
  apply isIso_of_mono_of_epi

/-- Let C be abelian, c any complex shape, and φ : S₁ ⟶ S₂ a morphism
between short exact sequences of complexes. If φ.τ₁ and φ.τ₃ are
quasi-isomorphisms, then φ.τ₂ is a quasi-isomorphism.
-/
lemma quasiIso_τ₂ (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₂ := by
  letI : QuasiIso φ.τ₁ := h₁
  letI : QuasiIso φ.τ₃ := h₃
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_homologyMap_τ₂ φ hS₁ hS₂ i inferInstance inferInstance
    (fun _ _ => inferInstance) (fun _ _ => inferInstance)

end HomologicalComplex.HomologySequence
