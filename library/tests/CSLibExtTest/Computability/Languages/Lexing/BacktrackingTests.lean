/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.Lexing.Backtracking
import CSLibExt.Computability.Automata.EpsilonNA.Thompson

/-! # Backtracking on repeated blocks with and without determinization -/

namespace Cslib.Language.Lexing.BacktrackingTests

open Cslib.Automata.Thompson RegularExpression Backtracking

private def expression := abc + abc.star * char 'd'

private def machine := (toεNFA expression).toNFA

private theorem accepts : machine.accepts = expression.matches' := by
  rw [machine, εNFA.toNFA_correct, accepts_toεNFA]

example : backtrackingCost machine (input 0) ([] : List (List Char × Bool)) = (0, 0) := rfl

-- A prefix partway through the next block is still readable.
example : (machine.eval ['a', 'b', 'c', 'a', 'b']).Nonempty :=
  reachable accepts 2 ⟨['c'], rfl⟩

-- The first scan on three blocks passes six characters beyond its last match.
example : scanLength machine (input 3) = 9 ∧
    IsMaximalMunchToken rules (input 3) ['a', 'b', 'c'] false ∧
    scanLength machine (input 3) - 3 = 6 :=
  scan_pass accepts 2

private def output := List.replicate 3 (['a', 'b', 'c'], false)

example : backtrackingCost machine (input 3) output = (18, 9) := by
  obtain ⟨hr, hb, _⟩ := (backtracking_quadratic accepts 3).2.2 output (tokenization 3)
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

example : backtrackingCost machine.toDFA.toNFA (input 3) output = (18, 9) := by
  have h : machine.toDFA.toNFA.accepts = expression.matches' := by
    rw [DFA.toNFA_correct, NFA.toDFA_correct, accepts]
  obtain ⟨hr, hb, _⟩ := (backtracking_quadratic h 3).2.2 output (tokenization 3)
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

-- No prefix of the nonempty remainder matches either rule.
example : ¬ ∃ ts, IsMaximalMunchTokenization rules ['a'] ts := by
  rintro ⟨_ | ⟨⟨p, _⟩, _⟩, h⟩
  · cases h
  · have hp := (isMaximalMunchTokenization_cons_iff.mp h).1
    obtain ⟨hne, hpre, i, _, hm, _⟩ := hp
    have he : p = ['a'] := hpre.eq_of_length (by
      exact Nat.le_antisymm hpre.length_le (List.length_pos_iff.mpr hne))
    subst p
    have miss : ∀ j : Fin rules.length, ['a'] ∉ rules[j].1.matches' := by decide
    exact miss i hm

end Cslib.Language.Lexing.BacktrackingTests
