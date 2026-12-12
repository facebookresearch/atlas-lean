/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.AutomatonWordProblem

/-!
# Automaton semigroups and monoids

A finite deterministic synchronous transducer presents a semigroup by composing its partial state
actions on finite words. The corresponding monoid also allows the empty composition. A complete
presentation is a table whose steps all come from a Mealy machine. The state set is nonempty;
the alphabet may be empty.

## References

* Daniele D’Angeli, Emanuele Rodaro and Jan Philipp Wächter, *Automaton semigroups and groups:
  on the undecidability of problems related to freeness and finiteness*, Israel Journal of
  Mathematics 237 (2020), 15–52, §2 and Remark 2.1, https://doi.org/10.1007/s11856-020-1972-5.
-/

@[expose] public section

namespace Cslib.Automata

/-- **Automaton semigroups and monoids.** A semigroup `S` has such a presentation if it is
multiplicatively isomorphic to the closure of the state actions of a deterministic synchronous
transducer with a finite nonempty state set and a finite (possibly empty) alphabet. The witnesses
for these finite types are taken in `Type`; `S` can live in any universe. Each state reads a word
to right, emits one letter per step, and fixes the empty word. The output is undefined if a
step is missing. Composition applies the right factor first. With `withIdentity := false` this
gives the semigroup closure of the actions; with `withIdentity := true` it gives the monoid
closure, also admitting the identity. For a monoid `S` the isomorphism preserves the unit.
With `requireComplete := true` the steps must agree with a Mealy machine on all states and letters;
with `requireComplete := false` partial steps are allowed. For the totality of state actions of a
complete table, see `SynchronousAutomaton.complete_iff_runOut_ne_none`.

See Daniele D’Angeli, Emanuele Rodaro and Jan Philipp Wächter, §2 and Remark 2.1 of
*Automaton semigroups and groups: on the undecidability of problems related to freeness and
finiteness*, https://doi.org/10.1007/s11856-020-1972-5. Here the alphabet may be empty. -/
def IsAutomatonAlgebra (S : Type*) [Semigroup S] (withIdentity requireComplete : Bool) : Prop :=
  ∃ (Q A : Type) (_ : Finite Q) (_ : Nonempty Q) (_ : Finite A)
    (T : SynchronousAutomaton Q A),
      (requireComplete = true →
        ∃ M : MealyMachine Q A A, ∀ q a, T.step q a = some (M.step q a)) ∧
      (if withIdentity then Nonempty (S ≃* T.generatedMonoid)
        else Nonempty (S ≃* T.generatedSemigroup))

/-- **Presentations by transition tables.** In the definition of an automaton semigroup or
monoid, the Mealy condition for the complete variant can equivalently be checked by completeness
of the table's transition relation. -/
theorem isAutomatonAlgebra_iff (S : Type*) [Semigroup S] (withIdentity requireComplete : Bool) :
    IsAutomatonAlgebra S withIdentity requireComplete ↔
      ∃ (Q A : Type) (_ : Finite Q) (_ : Nonempty Q) (_ : Finite A)
        (T : SynchronousAutomaton Q A),
          (requireComplete = true → T.transition.Complete) ∧
          (if withIdentity then Nonempty (S ≃* T.generatedMonoid)
            else Nonempty (S ≃* T.generatedSemigroup)) := by
  constructor
  · rintro ⟨Q, A, hQ, hne, hA, T, hT, hS⟩
    exact ⟨Q, A, hQ, hne, hA, T, fun h => T.complete_iff_exists_mealy.mpr (hT h), hS⟩
  · rintro ⟨Q, A, hQ, hne, hA, T, hT, hS⟩
    exact ⟨Q, A, hQ, hne, hA, T, fun h => T.complete_iff_exists_mealy.mp (hT h), hS⟩

end Cslib.Automata
