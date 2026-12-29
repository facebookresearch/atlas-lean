/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Basic

/-!
# Adding a history variable

In the framework of Abadi and Lamport, a specification `S = (Σ, F, N, L)` has a state space
`Σ ⊆ E × I` of pairs of an externally visible and an internal component, initial states `F ⊆ Σ`,
a next-state relation `N` on `Σ`, and a supplementary property `L`, a set of behaviors, that is, of
infinite sequences of states of `Σ`, closed under stuttering. A specification `Sʰ` is obtained from
`S` by **adding a history variable** when its states are the states of `S` together with a
component `h : H` that records past information without affecting the original components: the
five conditions `H1`–`H5` of `AddsHistoryVariable`.

Here a specification is given as its four components, in the form of `Cslib.AbadiLamport` of
`WantedExt.ComputerScience.RefinementMappingsWanted`: a set `states : Set (E × I)`, a set of
initial states `F : Set states`, a next-state relation `N : states → states → Prop` and a set
`L : Set (ℕ → states)` of behaviors, not required to be closed under stuttering. The states of
`Sʰ` are the elements of a set `statesH : Set (E × (I × H))`, which identifies `(E × I) × H` with
`E × (I × H)` as the source does.

## Main definitions

* `Cslib.AbadiLamport.forgetHistory`: the projection `Π_H` that drops the history component.
* `Cslib.AbadiLamport.AddsHistoryVariable`: conditions `H1`–`H5`.

## References

* [M. Abadi and L. Lamport, *The Existence of Refinement Mappings* (§5.1, conditions
  H1–H5)][abadi1988existence]
-/

@[expose] public section

namespace Cslib.AbadiLamport

/-- The projection `Π_H` from `E × (I × H)` onto `E × I` that forgets the history component.

Source: [M. Abadi and L. Lamport, *The Existence of Refinement Mappings* (§5.1, the projection
from Σ × H onto Σ)][abadi1988existence]. -/
def forgetHistory {E I H : Type*} (x : E × (I × H)) : E × I :=
  (x.1, x.2.1)

/-- The specification `(statesH, FH, NH, LH)` is obtained from the specification
`(states, F, N, L)` by **adding a history variable** with values in `H`: the five conditions of the
source. The components are arbitrary: `states` and `statesH` are any sets of states, and `L` and
`LH` are any sets of state sequences. The source also requires a supplementary property to be
closed under stuttering, which is not required here.

* `forget_mem` (`H1`): the states of `Sʰ` are states of `S` with an added component, that is,
  `statesH ⊆ states × H`;
* `initial_iff` (`H2`): `Π_H` maps the initial states of `Sʰ` onto the initial states of `S`;
* `step` (`H3`): every step of `Sʰ` simulates a step of `S` or a stutter: `Π_H` of the two states
  is a step of `N` or they have the same projection;
* `simulate` (`H4`): from every state of `Sʰ`, every step of `S` from its projection can be
  simulated: there is a next state of `Sʰ` that projects to the target of the step;
* `behaviors` (`H5`): `Lʰ = Π_H⁻¹(L)`, a behavior of `Sʰ` is in `Lʰ` exactly when the behavior of
  `S` that it simulates is in `L`, which is the pointwise projection of the behavior.

Source: [M. Abadi and L. Lamport, *The Existence of Refinement Mappings* (§5.1, conditions
H1–H5)][abadi1988existence]. -/
structure AddsHistoryVariable {E I H : Type*} (states : Set (E × I)) (F : Set states)
    (N : states → states → Prop) (L : Set (ℕ → states)) (statesH : Set (E × (I × H)))
    (FH : Set statesH) (NH : statesH → statesH → Prop) (LH : Set (ℕ → statesH)) : Prop where
  forget_mem : ∀ x ∈ statesH, forgetHistory x ∈ states
  initial_iff : ∀ s : states, s ∈ F ↔ ∃ x ∈ FH, forgetHistory x.1 = s.1
  step : ∀ x y : statesH, NH x y →
    forgetHistory x.1 = forgetHistory y.1 ∨
      ∃ s t : states, s.1 = forgetHistory x.1 ∧ t.1 = forgetHistory y.1 ∧ N s t
  simulate : ∀ s t : states, N s t → ∀ x : statesH, forgetHistory x.1 = s.1 →
    ∃ y : statesH, forgetHistory y.1 = t.1 ∧ NH x y
  behaviors : ∀ σ : ℕ → statesH, σ ∈ LH ↔ ∃ τ ∈ L, ∀ i, (τ i).1 = forgetHistory (σ i).1

end Cslib.AbadiLamport
