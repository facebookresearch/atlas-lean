/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.KripkeStructure
public import CSLibExt.Logics.Propositional.BDD.Basic

/-!
# BDD encoding of a finite Kripke structure

States are encoded as bit vectors of a fixed width, read off an assignment through a list of
current-state variables and a disjoint list of next-state variables. A reduced ordered binary
decision diagram represents a set of states when it is true exactly on the encodings of its
members; a BDD encoding of a Kripke structure consists of diagrams for the set of all states,
for the transition relation and for the states carrying each atomic proposition.

## Main definitions

* `Cslib.Logic.LegacyPL.BDD.RepresentsSet`: an ROBDD representing a set of states.
* `Cslib.KripkeStructure.BDDEncoding`: a BDD encoding of a Kripke structure.
-/

public section

namespace Cslib

namespace Logic.LegacyPL.BDD

/-- **ROBDD representing a set of states.** Fix a bit-width $n \in \mathbb N$, a function
$\mathrm{enc} : S \to \{0, 1\}^n$ encoding states as $n$-bit vectors, with $\mathrm{false}$ read
as $0$ and $\mathrm{true}$ as $1$, and a list $\bar v = (v_1, \dots, v_n)$ of natural-number
variables, and write $\sigma(\bar v) = (\sigma(v_1), \dots, \sigma(v_n))$ for an assignment
$\sigma : \mathbb N \to \mathrm{Bool}$. A reduced ordered binary decision diagram $B$ represents a
subset $A \subseteq S$ (with respect to $\mathrm{enc}$ and $\bar v$) if its evaluation
$B.\mathrm{eval}$ depends only on $\{v_1, \dots, v_n\}$ and, for every assignment $\sigma$,
$B.\mathrm{eval}\,\sigma = \mathrm{true}$ if and only if $\sigma(\bar v) = \mathrm{enc}(s)$ for
some $s \in A$. The repository page cited below takes $S$ finite and $\mathrm{enc}$ injective;
the definition does not need this, so it allows any $S$ and any $\mathrm{enc}$. A bit vector and
the list $\bar v$ are given here as functions on $\{0, \dots, n - 1\}$; this encoding is
introduced here.

Source: as defined on the repository page `graph/roadmap/Logic/temporal-logic/`
`model-checking-and-infinite-state-verification/model-checking-algorithms/`
`bdd-encoding-of-a-finite-kripke-structure.md`, which credits [J.-P. Katoen, *Model Checking*,
Lecture 18: Reduced Ordered Binary Decision Diagrams (slides 7/47-8/47 (injective bit-vector
encoding, pseudo-states, characteristic functions $\chi_T$ and $\Delta$))][katoen2019lec18]
(not read; unverified) and [J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking
with BDDs (slides 20/40 (interleaved variable ordering) and 28/40 (shared OBDDs for CTL model
checking))][katoen2019lec19] (not read; unverified). -/
@[expose] def RepresentsSet {S : Type*} {n : ℕ} (enc : S → Fin n → Bool) (v : Fin n → ℕ)
    (B : BDD) (A : Set S) : Prop :=
  B.IsROBDD ∧ (∀ σ τ : ℕ → Bool, (∀ i, σ (v i) = τ (v i)) → B.eval σ = B.eval τ) ∧
    ∀ σ : ℕ → Bool, B.eval σ = true ↔ ∃ s ∈ A, (fun i ↦ σ (v i)) = enc s

end Logic.LegacyPL.BDD

open Logic.LegacyPL

/-- **BDD encoding of a Kripke structure.** Let $M = (T, I, L)$ be a Kripke structure over a set
$S$ of states and a set $AP$ of atomic propositions. Fix a bit-width $n \in \mathbb N$, a function
$\mathrm{enc} : S \to \{0, 1\}^n$, and lists $\bar v = (v_1, \dots, v_n)$ and
$\bar v' = (v'_1, \dots, v'_n)$ of natural-number variables (current-state and next-state
variables). A BDD encoding of $M$ (with respect to $\mathrm{enc}$, $\bar v$ and $\bar v'$)
consists of an ROBDD $B_S$ representing the set $S$ of all states; an ROBDD $R$ whose evaluation
depends only on $\{v_1, \dots, v_n, v'_1, \dots, v'_n\}$ such that, for every assignment
$\sigma : \mathbb N \to \mathrm{Bool}$, $R.\mathrm{eval}\,\sigma = \mathrm{true}$ if and only if
$(s, t) \in T$, $\sigma(\bar v) = \mathrm{enc}(s)$ and $\sigma(\bar v') = \mathrm{enc}(t)$ for some
$s, t \in S$; and, for each $a \in AP$, an ROBDD $B_a$ representing
$\{s \in S \mid a \in L(s)\}$. Neither finiteness of $AP$, nonemptiness of $S$ or $I$, nor
totality of $T$ is required. The repository page cited below takes $S$ finite, $\mathrm{enc}$
injective, and the $2n$ entries of $\bar v$ and $\bar v'$ pairwise distinct; the definition does
not need this, so it allows any $S$, any $\mathrm{enc}$ and any lists.

Source: as defined on the repository page `graph/roadmap/Logic/temporal-logic/`
`model-checking-and-infinite-state-verification/model-checking-algorithms/`
`bdd-encoding-of-a-finite-kripke-structure.md`, which credits [J.-P. Katoen, *Model Checking*,
Lecture 18: Reduced Ordered Binary Decision Diagrams (slides 7/47-8/47 (injective bit-vector
encoding, pseudo-states, characteristic functions $\chi_T$ and $\Delta$))][katoen2019lec18]
(not read; unverified) and [J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking
with BDDs (slides 20/40 (interleaved variable ordering) and 28/40 (shared OBDDs for CTL model
checking))][katoen2019lec19] (not read; unverified). -/
structure KripkeStructure.BDDEncoding {State Atom : Type*} (M : KripkeStructure State Atom)
    {n : ℕ} (enc : State → Fin n → Bool) (v v' : Fin n → ℕ) where
  /-- The ROBDD $B_S$ of the set of all states. -/
  states : BDD
  /-- $B_S$ represents the set of all states. -/
  states_represents : states.RepresentsSet enc v Set.univ
  /-- The ROBDD $R$ of the transition relation. -/
  trans : BDD
  /-- $R$ is reduced and ordered. -/
  trans_isROBDD : trans.IsROBDD
  /-- $R$ depends only on the current-state and next-state variables. -/
  trans_dependsOnly : ∀ σ τ : ℕ → Bool, (∀ i, σ (v i) = τ (v i) ∧ σ (v' i) = τ (v' i)) →
    trans.eval σ = trans.eval τ
  /-- $R$ is true exactly on the encodings of transitions. -/
  trans_eval : ∀ σ : ℕ → Bool, trans.eval σ = true ↔
    ∃ s t, M.lts.Tr s () t ∧ (fun i ↦ σ (v i)) = enc s ∧ (fun i ↦ σ (v' i)) = enc t
  /-- The ROBDD $B_a$ of each atomic proposition $a$. -/
  label : Atom → BDD
  /-- $B_a$ represents the set of states labelled with $a$. -/
  label_represents : ∀ a, (label a).RepresentsSet enc v {s | M.label s a}

end Cslib
