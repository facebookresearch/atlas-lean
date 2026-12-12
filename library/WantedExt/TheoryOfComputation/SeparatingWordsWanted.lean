/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Card

@[expose] public section

universe u v

namespace Cslib.SeparatingWordsWanted

/-- An automaton separates two words when it accepts exactly one of them. -/
def Separates {α : Type u} {Q : Type v} (M : DFA α Q) (w x : List α) : Prop :=
  (w ∈ M.accepts ∧ x ∉ M.accepts) ∨ (x ∈ M.accepts ∧ w ∉ M.accepts)

/-- For distinct words over a finite nonempty alphabet, `sep(w, x)` is the least
number of states of a DFA accepting `w` and rejecting `x`. The returned number
is attained by an automaton on `Fin n` and is no greater than the state count
of any such finite-state automaton. A DFA's initial state witnesses nonemptiness
of its state type; its transition function is total, and acceptance means that
the final state after reading the word belongs to its accepting-state set.

Source: E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson,
"Remarks on separating words", DCFS 2011, LNCS 6808, pp. 147–157,
Section 1, doi:10.1007/978-3-642-22600-7_12, arXiv:1103.4513v1. -/
public def_wanted sep {α : Type u} [Fintype α] [Nonempty α]
    (w x : List α) (hne : w ≠ x) :
    {n : ℕ //
      (∃ M : DFA α (Fin n), w ∈ M.accepts ∧ x ∉ M.accepts) ∧
      ∀ (Q : Type v) [Fintype Q] (M : DFA α Q),
        w ∈ M.accepts → x ∉ M.accepts → n ≤ Fintype.card Q}

end Cslib.SeparatingWordsWanted
