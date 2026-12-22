/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.DA.AcceptedLengthWindow

/-! # Tests for length windows and their hypotheses -/

-- The alphabet may be empty: the only possible witness of nonemptiness is the empty word.
example (M : DFA Empty Unit) : M.accepts.Nonempty ↔ [] ∈ M.accepts := by
  constructor
  · intro h
    obtain ⟨w, hw, hlt⟩ := M.accepts_nonempty_iff_exists_length_lt_card.mp h
    have heq : w = [] := by
      apply List.length_eq_zero_iff.mp
      simpa using hlt
    exact heq ▸ hw
  · exact fun h => ⟨[], h⟩

-- The start state need not be the chosen source, nor need the target be accepting.
example (M : DFA Bool (Fin 4)) (q : Fin 4) (w : List Bool) (hw : 9 ≤ w.length) :
    ∃ u, M.evalFrom q u = M.evalFrom q w ∧ 9 ≤ u.length ∧ u.length < 13 := by
  simpa using M.exists_evalFrom_eq_length_window q w 9 hw

-- With four states one can genuinely have to check length seven, not just four through six.
example : ∃ M : DFA Unit (Fin 4), M.accepts.Infinite ∧
    IsLeast {n | 4 ≤ n ∧ ∃ w ∈ M.accepts, w.length = n} 7 := by
  obtain ⟨M, hi, _, hm⟩ := DFA.exists_unary_sharp_length_window 3
  exact ⟨M, hi, hm⟩

-- Without alphabet finiteness there can be infinitely many words of a single small length.
private def oneSymbol : DFA ℕ (Fin 3) where
  start := 0
  step q _ := if q = 0 then 1 else 2
  accept := {1}

example : oneSymbol.accepts.Infinite ∧ ∀ w ∈ oneSymbol.accepts, w.length = 1 := by
  have sink (w : List ℕ) : oneSymbol.evalFrom 2 w = 2 := by
    induction w with
    | nil => rfl
    | cons a w ih => exact ih
  constructor
  · exact Set.infinite_of_injective_forall_mem (f := fun i : ℕ => [i])
      (fun _ _ h => List.cons.inj h |>.1) (fun _ => rfl)
  · rintro (_ | ⟨a, _ | ⟨b, t⟩⟩) hw
    · exact congrArg Fin.val (show (0 : Fin 3) = 1 from hw)
    · rfl
    · change oneSymbol.evalFrom 2 t = 1 at hw
      rw [sink] at hw
      contradiction

#print axioms DFA.exists_evalFrom_eq_length_window
#print axioms DFA.accepts_nonempty_iff_exists_length_lt_card
#print axioms DFA.length_lt_card_of_accepts_finite
#print axioms DFA.accepts_infinite_iff_exists_length_window
#print axioms DFA.exists_unary_sharp_length_window
