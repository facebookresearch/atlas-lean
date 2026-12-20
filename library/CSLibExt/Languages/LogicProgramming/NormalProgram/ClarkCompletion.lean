/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.NormalProgram.SetSemantics

/-!
# Clark completion of a finite ground normal program

For a finite ground normal program `P` and a finite set `A` of atoms containing the atoms of `P`,
the completion has one formula for each atom `a ∈ A`: the equivalence between `a` and the
disjunction of the bodies of the rules of `P` with head `a`. Formulas are read as predicates on
sets of atoms, so the completion is the image of `A` under the map sending `a` to the predicate
`I ↦ (a ∈ I ↔ ∃ r ∈ P, r.head = a ∧ r.BodyHolds I)`.

## Main definitions

- `WantedExt.Logic.ClarkCompletionWanted.clark_completion`: the completion of `P` over `A`,
  with its characterization.

## References

- V. Lifschitz, *Foundations of logic programming* (1996), §3.8, p. 38: the completion of a finite
  normal program, one equivalence for each atom.
- E. Erdem and V. Lifschitz, *Tight logic programs* (2003), §3, p. 5: the formula `Comp(Π, A)`
  for each atom `A` and the completion as the set of these formulas.
-/

@[expose] public section

namespace WantedExt.Logic.ClarkCompletionWanted

open Cslib.LogicProgramming

open Classical in
/-- Clark completion of a finite ground normal program over the finite ambient atom set `A`.
Propositional formulas are represented semantically as predicates on interpretations `Set α`.
The completion contains exactly the equivalences between each atom in `A` and the disjunction
of the bodies of rules with that head. `GroundRule.BodyHolds` interprets positive body atoms
conjunctively and negation as failure as classical negation. The existential disjunction is
false when there is no rule with the given head, including atoms of `A` outside `P.heads`.
The hypothesis `P.atoms ⊆ A` records the convention of Lifschitz (1996), §3.8, p. 38, that the
completion has one formula for every atom, so that `A` contains every atom of `P`; the
construction does not use it.

Sources: V. Lifschitz, *Foundations of logic programming* (1996), §3.8, pp. 37–38,
https://www.cs.utexas.edu/~vl/papers/flp.ps; E. Erdem and V. Lifschitz,
*Tight logic programs* (2003), §3, p. 5, https://arxiv.org/abs/cs/0302038. -/
noncomputable def clark_completion {α : Type*} (P : NormalProgram α) (A : Finset α)
    (_hPA : P.atoms ⊆ A) :
    { Γ : Finset (Set α → Prop) //
      ∀ φ, φ ∈ Γ ↔ ∃ a ∈ A,
        φ = fun I => (a ∈ I ↔ ∃ r ∈ P, r.head = a ∧ r.BodyHolds I) } :=
  ⟨A.image fun a I => (a ∈ I ↔ ∃ r ∈ P, r.head = a ∧ r.BodyHolds I), fun φ => by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩⟩

end WantedExt.Logic.ClarkCompletionWanted
