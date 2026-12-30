/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.TreeAutomata

/-!
# Language equivalence of Muller and parity tree automata

This module records the two directions of the equivalence as one wanted statement.
-/

@[expose] public section

namespace Cslib.Logic.TreeAutomata

/-- For any finite alphabet, Thomas states that every Muller tree automaton has a parity
(Rabin chain) tree automaton over the same alphabet accepting exactly the same infinite full
binary trees, and conversely every parity tree automaton has such a Muller tree automaton.
Both automata have finite state types, which need not be the same.

Source: [W. Thomas, *Languages, Automata, and Logic* (Theorem 6.5 and the preceding
remark)][thomas1996languages] (not read; unverified). -/
public theorem_wanted muller_parity_language_equivalence {A Q : Type*} [Finite A] [Finite Q] :
    (∀ M : MullerTreeAutomaton Q A,
      ∃ (R : Type*) (_ : Finite R) (P : ParityTreeAutomaton R A), P.language = M.language) ∧
    (∀ P : ParityTreeAutomaton Q A,
      ∃ (R : Type*) (_ : Finite R) (M : MullerTreeAutomaton R A), M.language = P.language)

end Cslib.Logic.TreeAutomata
