/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FinitelyManyBOnEachPath

/-!
# Separation of Büchi and Muller tree languages: target statement
-/

public section

namespace Cslib.Logic.TreeAutomata

universe u

/-- On full infinite binary trees over $a$ (`false`) and $b$ (`true`), let $T_2$ require
that each infinite path visits only finitely many nodes labelled $b$. A deterministic Muller
machine recognizes $T_2$: each state and letter determine exactly one ordered pair of child
states. No Büchi tree automaton recognizes $T_2$, but one recognizes its complement, the trees
with an infinite path visiting infinitely many nodes labelled $b$. Over this alphabet the
Büchi tree languages form a proper subset of the Muller tree languages and are not closed
under complement.

Source: [W. Thomas, *Languages, Automata, and Logic* (Examples 6.2 and 6.3, including the
argument for Example 6.3 attributed to Rabin)][thomas1996languages] (not read; unverified). -/
public theorem_wanted buchi_tree_languages_strictly_weaker_than_muller :
    let buchi : Set (Set (Tree Bool)) :=
      {K | ∃ (Q : Type u) (_ : Finite Q) (B : BuchiTreeAutomaton Q Bool), B.language = K}
    (∃ (Q : Type u) (_ : Finite Q) (M : MullerTreeAutomaton Q Bool),
      (∀ (q : Q) (a : Bool), ∃! p : Q × Q, (q, a, p) ∈ M.trans) ∧
      M.language = finitelyManyBOnEachPath) ∧
    finitelyManyBOnEachPath ∉ buchi ∧
    finitelyManyBOnEachPathᶜ = {t | ∃ π : ωSequence Bool, true ∈ infOnPath t π} ∧
    finitelyManyBOnEachPathᶜ ∈ buchi ∧
    buchi ⊂ {K | IsRecognizable.{0, u} K} ∧
    ¬ ∀ K ∈ buchi, Kᶜ ∈ buchi

end Cslib.Logic.TreeAutomata
