/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logic.SLDResolution
public import Mathlib.ModelTheory.Semantics

/-!
# Soundness of first-order binary resolution and factoring

Clauses here need not be definite. We use the same atoms and curried encoding for unification
as in SLD resolution, but allow either sign on each occurrence of an atom.
-/

@[expose] public section

namespace WantedExt.Logic.FirstOrderResolutionSoundnessWanted

open Cslib.Unification
open Cslib.LogicProgramming.SLD (Atom Substitution encodeAtom encodeTerm)

universe u v w

/-- A clause is a finite multiset of signed relational atoms, interpreted as a disjunction.
The sign `true` means positive and `false` means negative. Variables are natural numbers. -/
abbrev Clause (L : FirstOrder.Language.{u, v}) := Multiset (Atom L × Bool)

variable {L : FirstOrder.Language.{u, v}}

/-- The variables occurring in the arguments of any literal of a clause. -/
def Clause.vars (C : Clause L) : Set ℕ := {x | ∃ l ∈ C, x ∈ l.1.vars}

/-- Simultaneously substitute terms for variables in every atom, preserving signs and
multiplicities. -/
def Clause.subst (C : Clause L) (σ : Substitution L) : Clause L :=
  C.map fun l ↦ (l.1.subst σ, l.2)

/-- The binary resolvent for remainders $C$ and $D$ after removing the two opposite-sign
pivots: apply the unifier $\sigma$ to the multiset sum of the remainders. -/
def resolvent (C D : Clause L) (σ : Substitution L) : Clause L :=
  Clause.subst (C + D) σ

/-- The factor for remainder $C$ and retained literal $l$: apply the unifier $\sigma$ after
keeping one of the two selected occurrences. -/
def factor (C : Clause L) (l : Atom L × Bool) (σ : Substitution L) : Clause L :=
  Clause.subst (l ::ₘ C) σ

/-- A structure satisfies the universal closure of a clause if every assignment makes at
least one signed atom true. In a nonempty structure the empty clause never holds. -/
def Holds (M : Type w) [L.Structure M] (C : Clause L) : Prop :=
  ∀ v : ℕ → M, ∃ l ∈ C, ((l.1.predicate.formula l.1.args).Realize v ↔ l.2 = true)

/-- Finite derivations from a set of clauses by variable permutations, binary resolution on
variable-disjoint premises and factoring of two same-sign occurrences. Both inference rules
use a most general unifier of the selected atoms. -/
inductive Derivable (S : Set (Clause L)) : Clause L → Prop
  | input {C} : C ∈ S → Derivable S C
  | rename {C} (ρ : Equiv.Perm ℕ) :
      Derivable S C → Derivable S (C.map fun l ↦ (l.1.relabel ρ, l.2))
  | resolve {C D : Clause L} {A B : Atom L} (σ : Substitution L) :
      Derivable S ((A, true) ::ₘ C) → Derivable S ((B, false) ::ₘ D) →
      Disjoint (Clause.vars ((A, true) ::ₘ C)) (Clause.vars ((B, false) ::ₘ D)) →
      IsMGU (encodeTerm ∘ σ) [(encodeAtom A, encodeAtom B)] →
      Derivable S (resolvent C D σ)
  | factor {C : Clause L} {A B : Atom L} {p : Bool} (σ : Substitution L) :
      Derivable S ((A, p) ::ₘ (B, p) ::ₘ C) →
      IsMGU (encodeTerm ∘ σ) [(encodeAtom A, encodeAtom B)] →
      Derivable S (factor C (A, p) σ)

/-- **Soundness of first-order binary resolution and factoring.** Waldmann's soundness claim
for universally closed clauses in any nonempty structure, with $\sigma$ a most general unifier
of the selected atoms $A$ and $B$ in each rule:

* If the structure satisfies $C \vee A$ and $D \vee \neg B$ and the clauses share no variables,
  it satisfies $\sigma(C \vee D)$.
* If it satisfies $C \vee L \vee L'$ with $L$ and $L'$ of the same sign on $A$ and $B$,
  it satisfies $\sigma(C \vee L)$.
* If the empty clause has a finite derivation from a possibly infinite set $S$ by these
  rules and variable renaming, the structure cannot satisfy every clause in $S$.

Source: [U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for Informatics,
2019/20 (Section 3.11, the general resolution calculus and Proposition 3.32)][waldmann2019ar1]
(not read; unverified). -/
public theorem_wanted resolution_factoring_sound (L : FirstOrder.Language.{u, v})
    (M : Type w) [L.Structure M] [Nonempty M] :
    (∀ (C D : Clause L) (A B : Atom L) (σ : ℕ → L.Term ℕ),
      Disjoint (Clause.vars ((A, true) ::ₘ C)) (Clause.vars ((B, false) ::ₘ D)) →
      IsMGU (encodeTerm ∘ σ) [(encodeAtom A, encodeAtom B)] →
      Holds M ((A, true) ::ₘ C) → Holds M ((B, false) ::ₘ D) → Holds M (resolvent C D σ)) ∧
    (∀ (C : Clause L) (A B : Atom L) (p : Bool) (σ : ℕ → L.Term ℕ),
      IsMGU (encodeTerm ∘ σ) [(encodeAtom A, encodeAtom B)] →
      Holds M ((A, p) ::ₘ (B, p) ::ₘ C) → Holds M (factor C (A, p) σ)) ∧
    (∀ S : Set (Clause L), Derivable S 0 → ¬ ∀ C ∈ S, Holds M C)

end WantedExt.Logic.FirstOrderResolutionSoundnessWanted
