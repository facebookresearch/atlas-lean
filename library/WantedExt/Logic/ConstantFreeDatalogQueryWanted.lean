/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Lattice.Indexed

@[expose] public section

namespace WantedExt.Logic.ConstantFreeDatalogQueryWanted

universe u v

/-- **Constant-free Datalog query.** An atom is $P(x_1,\ldots,x_k)$, with
$k\geq 0$ and variables indexed by natural numbers. A rule consists of one head atom
and a finite list of body atoms; variables may repeat, and head variables need not
occur in the body. A program $\Pi$ is a finite set of rules. Its intensional symbols
are the head symbols, and its extensional symbols are the other symbols occurring
in its rules. A query over a relational vocabulary $\sigma$ is a pair $(\Pi,R)$,
where all extensional symbols belong to $\sigma$, no intensional symbol belongs
to $\sigma$, and $R$ is intensional.

For every universe $A$, finite or infinite, every interpretation of $\sigma$ on
$A$, and every ordering $\rho_1,\ldots,\rho_n$ of the rules, the query has answer
$q(A)=\bigcup_{i\geq 0}R_i$. Initially every intensional relation is empty.
At stage $i+1$, apply $\rho_{1+(i\bmod n)}$: evaluate its extensional body atoms
in the input structure and its intensional body atoms at stage $i$, using the
same element at every occurrence of a variable. Add precisely the resulting
head tuples to the previous head relation, and leave every other intensional
relation unchanged. Assignments need values only for variables occurring in the
rule, so this definition also permits an empty universe and nullary atoms.

Source: M. Grohe and G. Schwandtner, *The Complexity of Datalog on Linear Orders*,
Logical Methods in Computer Science 5(1), Paper 4, 2009, Section 2.1, pp. 2–3,
https://doi.org/10.2168/LMCS-5(1:4)2009; https://arxiv.org/abs/0902.1179v2.
See also M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris,
*Database Theory: Querying Data*, preliminary version of 19 August 2022,
Definition 35.15, p. 326, https://github.com/pdm-book/community. -/
def_wanted constantFreeDatalogQuery (Symbol : Type u) (arity : Symbol → ℕ)
    (σ : Set Symbol) :
  let Atom := Σ s : Symbol, Fin (arity s) → ℕ
  let Rule := Atom × List Atom
  let Query := {q : Finset Rule × Symbol //
    let IDB : Set Symbol := {s | ∃ ρ ∈ q.1, ρ.1.1 = s}
    let EDB : Set Symbol :=
      {s | s ∉ IDB ∧ ∃ ρ ∈ q.1, ∃ a ∈ ρ.2, a.1 = s}
    q.2 ∈ IDB ∧ EDB ⊆ σ ∧ ∀ s ∈ IDB, s ∉ σ}
  (q : Query) →
  let IDB : Set Symbol := {s | ∃ ρ ∈ q.1.1, ρ.1.1 = s}
  {answer : (A : Type v) →
      ((s : Symbol) → s ∈ σ → Set (Fin (arity s) → A)) →
      (n : ℕ) → (Fin n → Rule) → Set (Fin (arity q.1.2) → A) //
    ∀ (A : Type v) (I : (s : Symbol) → s ∈ σ → Set (Fin (arity s) → A))
      (n : ℕ) (order : Fin n → Rule),
      Function.Injective order →
      (∀ ρ, ρ ∈ q.1.1 ↔ ∃ j, order j = ρ) →
      ∃ stages : ℕ → (s : Symbol) → Set (Fin (arity s) → A),
        (∀ s ∈ IDB, stages 0 s = ∅) ∧
        (∀ (i : ℕ) (j : Fin n), j.1 = i % n →
          let ρ := order j
          stages (i + 1) ρ.1.1 = stages i ρ.1.1 ∪
            {a | ∃ valuation : ℕ → Option A,
              (∀ p, valuation (ρ.1.2 p) = some (a p)) ∧
              ∀ atom ∈ ρ.2, ∃ b : Fin (arity atom.1) → A,
                (∀ p, valuation (atom.2 p) = some (b p)) ∧
                ((atom.1 ∈ IDB ∧ b ∈ stages i atom.1) ∨
                  (atom.1 ∉ IDB ∧ ∃ h : atom.1 ∈ σ, b ∈ I atom.1 h))}) ∧
        (∀ (i : ℕ) (j : Fin n), j.1 = i % n →
          ∀ s ∈ IDB, s ≠ (order j).1.1 → stages (i + 1) s = stages i s) ∧
        answer A I n order = ⋃ i : ℕ, stages i q.1.2}

end WantedExt.Logic.ConstantFreeDatalogQueryWanted
