/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Testing.MealyConformance

/-! # State conformance and fault domains of Mealy machines -/

public section

namespace Cslib.Automata.MealyMachine

universe u

/-- **State conformance and bounded fault domains.** A deterministic, completely specified
Mealy machine over finite input and output alphabets produces one output letter per input
letter. The existing `Conforms` predicate compares output words from the respective initial
states on every input word. For `m ≥ 1`, the existing `InFaultDomain` predicate counts all
implementation states and requires their state space to be finite with cardinality at most `m`.
The requested completeness predicate accepts arbitrary sets of input words: a suite is
`m`-complete exactly when every implementation in the fault domain that agrees with the
specification on all tested words conforms to it. No finiteness restriction is placed on the
suite. Determinism and complete specification are encoded by the total `MealyMachine.step`.

Sources: J. Peleska, *Complete property-oriented testing with symbolic methods*, project report,
University of Bremen, §1, p. 1; T. S. Chow, "Testing software design modeled by finite-state
machines", IEEE Transactions on Software Engineering SE-4(3):178–187, 1978. -/
def_wanted stateConformance {State In Out : Type*} [Finite State] [Finite In] [Finite Out]
    (M : MealyMachine State In Out) :
    { complete : ℕ → Set (List In) → Prop //
      (∀ xs : List In, (M.runOut M.start xs).length = xs.length) ∧
      (∀ {State' : Type u} (impl : MealyMachine State' In Out),
        impl.Conforms M ↔ ∀ xs : List In, impl.runOut impl.start xs = M.runOut M.start xs) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ {State' : Type u} (impl : MealyMachine State' In Out),
        impl.InFaultDomain m ↔ Finite State' ∧ Nat.card State' ≤ m) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ tests : Set (List In),
        complete m tests ↔ ∀ {State' : Type u} (impl : MealyMachine State' In Out),
          impl.InFaultDomain m →
          (∀ xs ∈ tests, impl.runOut impl.start xs = M.runOut M.start xs) → impl.Conforms M) }

end Cslib.Automata.MealyMachine
