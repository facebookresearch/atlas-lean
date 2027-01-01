/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.Transducers.SynchronousSubsequential
public import CSLibExt.Computability.Decidability.Basic

/-!
# Membership in the composition closure of synchronous subsequential relations is undecidable

The target statement that membership in the composition closure of synchronous subsequential
relations, and the reachability, emptiness, universality and inclusion problems of
self-constructing automata whose letters act by such relations, are undecidable, for inputs
encoded by `Cslib.Automata.SynchronousSubsequential.LetterCode` and
`Cslib.Automata.SynchronousSubsequential.AutomatonCode`.
-/

@[expose] public section

namespace Cslib.Automata.SynchronousSubsequential

open Cslib.Decidability

/-- **Membership in the composition closure of synchronous subsequential relations is
undecidable.** The relations and automata are given as encodings, and undecidability is stated
for the promise problems: no predicate decidable by a multi-stack machine agrees, on every valid
input with words over the alphabet $\Omega$ of the input, with membership of a pair $(x, y)$ in
the composition closure of the relations of the codes; with reachability of $(x, y)$ by the
self-constructing automaton of an encoding; with acceptance of some word; with acceptance of
every word; or, for two encodings with the same number of letters, with inclusion of the first
language in the second.

[C. Wurm, *Synchronous subsequentiality and approximations to undecidable problems* (Theorem 9
and Corollary 10, Section 4)][wurm2015synchronous] (not read; unverified) states that, given
$R_1, \dots, R_k \in \mathrm{SyS}$, each by a synchronous subsequential transducer, and
$(x, y) \in \Omega^* \times \Omega^*$, it is undecidable whether
$(x, y) \in \{R_1, \dots, R_k\}^{\oplus}$, equivalently that the reachability problem is
undecidable for self-constructing automata whose letters act by relations in $\mathrm{SyS}$,
and that for such automata with a finite accepting relation the emptiness, universality and
inclusion problems are undecidable. -/
public theorem_wanted not_tm2Decidable_mem_compositionClosure_and_automaton_problems :
    (¬∃ p : LetterCode × (List ℕ × List ℕ) → Prop, TM2Decidable p ∧
      ∀ (L : LetterCode) (x y : List ℕ), LetterCode.IsValid L → (∀ a ∈ x, a < L.1) →
        (∀ a ∈ y, a < L.1) → (p (L, x, y) ↔ compositionClosure (LetterCode.relations L) x y)) ∧
    (¬∃ p : AutomatonCode × (List ℕ × List ℕ) → Prop, TM2Decidable p ∧
      ∀ (M : AutomatonCode) (x y : List ℕ), AutomatonCode.IsValid M → (∀ a ∈ x, a < M.1.1) →
        (∀ a ∈ y, a < M.1.1) → (p (M, x, y) ↔ (AutomatonCode.toAutomaton M).Reaches x y)) ∧
    (¬∃ p : AutomatonCode → Prop, TM2Decidable p ∧
      ∀ M : AutomatonCode, AutomatonCode.IsValid M →
        (p M ↔ ∃ w, (AutomatonCode.toAutomaton M).Accepts w)) ∧
    (¬∃ p : AutomatonCode → Prop, TM2Decidable p ∧
      ∀ M : AutomatonCode, AutomatonCode.IsValid M →
        (p M ↔ ∀ w, (AutomatonCode.toAutomaton M).Accepts w)) ∧
    ¬∃ p : AutomatonCode × AutomatonCode → Prop, TM2Decidable p ∧
      ∀ M₁ M₂ : AutomatonCode, AutomatonCode.IsValid M₁ → AutomatonCode.IsValid M₂ →
        M₁.1.2.2.length = M₂.1.2.2.length →
          (p (M₁, M₂) ↔ ∀ w, w ∈ AutomatonCode.language M₁ → w ∈ AutomatonCode.language M₂)

end Cslib.Automata.SynchronousSubsequential
