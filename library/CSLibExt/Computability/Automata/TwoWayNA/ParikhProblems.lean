/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.TwoWayNA.ParikhEncoding
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Decidability.Basic

/-!
# Decision problems for two-way Parikh automata

Resource bounds are on finite binary strings. On a restricted family, an upper-bound machine
need only give the right answers on encodings satisfying the promise. Conversely, a reduction
for hardness must send *every* input to such an encoding, not exploit ill-formed or out-of-class
instances. In particular no algorithm for testing bounded visitation is assumed.

Source: Filiot, Guha and Mazzocchi, *Two-Way Parikh Automata*, §§2–5,
<https://arxiv.org/abs/1907.09362v1>.
-/

@[expose] public section

namespace Cslib.Automata.TwoWayParikh

open MetaMathlibExt.ComplexityTheory

/-- All valid members of a promised family have correct answers from one total machine. -/
def DecidableOn {I : Type*} (enc : I → List Bool) (valid yes : I → Prop) : Prop :=
  ∃ answer : List Bool → Bool, Decidability.TM2Decidable (fun x => answer x = true) ∧
    ∀ i, valid i → (answer (enc i) = true ↔ yes i)

/-- Membership and polynomial-time many-one hardness, both respecting the input promise. -/
def CompleteOn {I : Type*} (C : DecisionComplexityClass) (enc : I → List Bool)
    (valid yes : I → Prop) : Prop :=
  (∃ L ∈ C, ∀ i, valid i → (L (enc i) = true ↔ yes i)) ∧
    ∀ L ∈ C, ∃ f : List Bool → List Bool, IsPolyTime f ∧
      ∀ x, ∃ i, valid i ∧ f x = enc i ∧ (L x = true ↔ yes i)

/-- A computable transformation producing a description of an equivalent machine in the
specified target family. The integer-vector dimension need not be the same. -/
def Translates (source target : Machine → Prop) : Prop :=
  ∃ f : List Bool → List Bool, Computable f ∧ ∀ m, m.Valid → source m →
    ∃ t, t.Valid ∧ target t ∧ t.alphabet = m.alphabet ∧ t.encode = f m.encode ∧
      ∀ w, t.Accepts w ↔ m.Accepts w

/-- Universality is relative to *all* words on the declared alphabet, including the empty word. -/
def Universal (m : Machine) : Prop := ∀ w, (∀ a ∈ w, a < m.alphabet) → m.Accepts w

/-- Both machines in a comparison are over the same alphabet and meet the same restriction. -/
def Comparable (p : Machine → Prop) (m : Machine × Machine) : Prop :=
  m.1.Valid ∧ m.2.Valid ∧ m.1.alphabet = m.2.alphabet ∧ p m.1 ∧ p m.2

/-- Inclusion uses the first language as the subset. -/
def Included (m : Machine × Machine) : Prop := ∀ w, m.1.Accepts w → m.2.Accepts w

/-- Equivalence is agreement on all words. -/
def Equivalent (m : Machine × Machine) : Prop := ∀ w, m.1.Accepts w ↔ m.2.Accepts w

/-- The class of complements of NEXP languages: the decision problems $L$ whose complement $L^c$ is
in `NEXP`. -/
def coNEXP : DecisionComplexityClass := {L | Lᶜ ∈ Complexity.Classes.NEXP}

end Cslib.Automata.TwoWayParikh
