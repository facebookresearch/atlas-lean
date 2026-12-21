/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.NormalProgram.ClarkCompletion
public import CSLibExt.Logic.SupportedModels

/-!
# Models of the Clark completion are the supported models

For a finite ground normal logic program `P` over a finite ambient atom set `A` containing every
atom of `P`, an interpretation over `A` (a set `I ⊆ A`) satisfies every formula in the Clark
completion of `P` over `A` if and only if `I` is a supported model of `P`.

## Main results

- `Cslib.LogicProgramming.NormalProgram.isModel_clarkCompletion_iff_isSupportedModel`:
  characterizes the supported models of `P` as the subsets of `A` satisfying every formula of
  `WantedExt.Logic.ClarkCompletionWanted.clark_completion P A hPA`.

## References

- [V. Lifschitz, *Foundations of Logic Programming*
  (§3.8, Proposition 3.19, p. 38)][lifschitz1999flp].
-/

@[expose] public section

namespace Cslib.LogicProgramming.NormalProgram

open WantedExt.Logic.ClarkCompletionWanted
open MathlibExt.Logic.SupportedModelsWanted

open Classical in
/-- **Models of the Clark completion are the supported models.** Let `P` be a finite ground normal
logic program over a type `α` of atoms, let `A` be a finite set of atoms containing all atoms of
`P` (`P.atoms ⊆ A`), and let `I` be a set of atoms (`Set α`). Then `I` is contained in `A` and
satisfies every formula in the Clark completion `(clark_completion P A hPA).1` if and only if `I`
is a supported model of `P` (`IsSupportedModel P I`), meaning `I` is a model of `P` and every atom
of `I` is the head of a rule of `P` whose body holds in `I`.

The containment `I ⊆ A` restricts `I` to an interpretation over the ambient atom set `A`, because
`clark_completion P A hPA` contains one equivalence formula per atom of `A` and places no
constraint on atoms outside `A`. The statement holds without nonemptiness assumptions on `α`, `P`,
or `A`, including `P = ∅` and atoms of `A` that occur as no rule head.

Source: [V. Lifschitz, *Foundations of Logic Programming*
(§3.8, Proposition 3.19, p. 38)][lifschitz1999flp]. -/
public theorem isModel_clarkCompletion_iff_isSupportedModel {α : Type*}
    (P : NormalProgram α) (A : Finset α) (hPA : P.atoms ⊆ A) (I : Set α) :
    (I ⊆ (A : Set α) ∧ ∀ φ ∈ (clark_completion P A hPA).1, φ I) ↔
      IsSupportedModel P I := by
  have hcomp : ∀ φ, φ ∈ (clark_completion P A hPA).1 ↔
      ∃ a ∈ A, φ = fun J => (a ∈ J ↔ ∃ r ∈ P, r.head = a ∧ r.BodyHolds J) :=
    (clark_completion P A hPA).2
  constructor
  · rintro ⟨hIA, hsat⟩
    have hiff : ∀ a ∈ A, a ∈ I ↔ ∃ r ∈ P, r.head = a ∧ r.BodyHolds I := by
      intro a ha
      exact hsat _ ((hcomp _).mpr ⟨a, ha, rfl⟩)
    refine ⟨?_, ?_⟩
    · intro r hr hbody
      have hhead : r.head ∈ A := hPA (NormalProgram.head_mem_atoms hr)
      exact (hiff r.head hhead).mpr ⟨r, hr, rfl, hbody⟩
    · intro a ha
      exact (hiff a (hIA ha)).mp ha
  · rintro ⟨hmodel, hsupp⟩
    refine ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨r, hr, rfl, _⟩ := hsupp a ha
      exact Finset.mem_coe.mpr (hPA (NormalProgram.head_mem_atoms hr))
    · intro φ hφ
      obtain ⟨a, _, rfl⟩ := (hcomp φ).mp hφ
      exact ⟨fun ha => hsupp a ha, fun ⟨r, hr, hhead, hbody⟩ => hhead ▸ hmodel r hr hbody⟩

end Cslib.LogicProgramming.NormalProgram
