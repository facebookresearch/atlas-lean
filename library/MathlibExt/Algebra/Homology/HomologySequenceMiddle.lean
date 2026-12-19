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

For a morphism between two actual short exact sequences of homological
complexes, the middle homology map is controlled by the original outer maps
at the same and neighbouring degrees. The connecting maps and their squares
are those of the native homology sequence. No comparison outcome is data.

The existence of a predecessor or successor is treated separately. When a
neighbour is absent, the native endpoint inclusion or projection supplies
the needed Mono or Epi condition. In particular, no unboundedness or
two-sided-neighbour hypothesis is imposed on the complex shape.

The final quasi-isomorphism theorem completes the middle case of the native
three-component homology-sequence comparison, for any `ComplexShape`.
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

/-- **Outer monicity and incoming surjectivity make the middle homology map monic.**

Let `C` be abelian, `c` any complex shape, and `φ : S₁ ⟶ S₂` a morphism
between the two actual short exact sequences. At an index `i`, assume
\[
 H_i(\varphi_1),H_i(\varphi_3)\text{ are monic},\qquad
 H_j(\varphi_3)\text{ is epic whenever }c.Rel\ j\ i.
\]
Then `H_i(φ.τ₂)` is monic. With an incoming neighbour the native four-lemma
uses the actual connecting map into `H_i(S.X₁)`. With none, the native
endpoint inclusion is monic and the three-object comparison applies.

Source: native homology-sequence slices and the first four-lemma. -/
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

/-- **Outer epimorphy and outgoing injectivity make the middle homology map epic.**

For the same original data and an index `i`, assume
\[
 H_i(\varphi_1),H_i(\varphi_3)\text{ are epic},\qquad
 H_j(\varphi_1)\text{ is monic whenever }c.Rel\ i\ j.
\]
Then `H_i(φ.τ₂)` is epic. The actual outgoing connecting map gives the
four-term comparison when a successor exists. Otherwise the native
endpoint projection is epic and the right-exact three-object comparison
proves the result. No missing-neighbour homology is assumed to vanish.

Source: native homology-sequence slices and the second four-lemma. -/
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

/-- **The actual outer isomorphisms and neighbouring tests identify middle homology.**

At `i`, suppose the two original outer homology maps are isomorphisms,
the third-component maps are epic at incoming neighbours, and the
first-component maps are monic at outgoing neighbours. Then
\[H_i(\varphi_2)\text{ is an isomorphism}.\]
The two proved middle comparison laws and native abelian balancedness
give this conclusion; no middle isomorphism or homology model is supplied.

Source: the two native middle comparison proofs above. -/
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

/-- **Two actual outer quasi-isomorphisms give the middle quasi-isomorphism.**

For any complex shape `c`, if `φ.τ₁` and `φ.τ₃` are quasi-isomorphisms,
then so is `φ.τ₂`:
\[QIso(\varphi_1)\land QIso(\varphi_3)\Longrightarrow QIso(\varphi_2).\]
At each index, their native homology-map isomorphisms satisfy the actual
same-degree and neighbouring comparison hypotheses. The explicit native
`QuasiIsoAt` bridge then gives the middle quasi-isomorphism. No boundedness,
cycle-resolution outcome or expected middle `QuasiIso` is a hypothesis.

Source: native `quasiIso_iff`, `quasiIsoAt_iff_isIso_homologyMap`, and the
proved middle homology comparison. -/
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
