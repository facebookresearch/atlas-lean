/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.PEG.WellFormed

/-! # Tests for well-formed parsing expression grammars -/

namespace Cslib.PEG

-- A grammar over `Fin 2` with one nonterminal `A`.
private abbrev single (rule start : Expr (Fin 2) Unit) : Grammar (Fin 2) where
  NT := Unit
  rules := fun _ => rule
  start := start

private abbrev A : Expr (Fin 2) Unit := .nonterminal ()

-- `A ← 0 A / ε`: the recursive call follows a terminal, so the grammar is well-formed and complete.
example : (single (.choice (.seq (.terminal 0) A) .epsilon) A).WellFormed := by decide +kernel

example : (single (.choice (.seq (.terminal 0) A) .epsilon) A).Complete :=
  ((Grammar.wellFormed_complete _).2.1 (by decide +kernel)).2

-- `A ← A 0 / 0` is direct left recursion, found by the iteration and by the theorem.
example : ¬ (single (.choice (.seq A (.terminal 0)) (.terminal 0)) A).WellFormed := by
  decide +kernel

example : ¬ (single (.choice (.seq A (.terminal 0)) (.terminal 0)) A).WellFormed :=
  (Grammar.wellFormed_complete _).2.2.2.2 () 0 rfl

-- `A ← !0 A` is left recursion behind a part that consumes nothing.
example : ¬ (single (.seq (.not (.terminal 0)) A) A).WellFormed := by decide +kernel

-- Mutual left recursion: `A ← B 0 / 0` and `B ← A 1 / 1`.
private abbrev mutualGrammar : Grammar (Fin 2) where
  NT := Bool
  rules := fun b => if b then .choice (.seq (.nonterminal false) (.terminal 0)) (.terminal 0)
    else .choice (.seq (.nonterminal true) (.terminal 1)) (.terminal 1)
  start := .nonterminal true

example : ¬ mutualGrammar.WellFormed := by decide +kernel

-- A repetition is well-formed if its body cannot succeed without consuming input.
example : (single .epsilon (.star (.terminal 0))).WellFormed := by decide +kernel

example : ¬ (single .epsilon (.star .epsilon)).WellFormed := by decide +kernel

-- `0 ε*` is a well-formed expression, as `0` always consumes, but it does not handle the input `0`.
-- So the grammar has to require that each expression occurring in it, here also `ε*`, be
-- well-formed.
example : WellFormed (fun _ : Unit => .epsilon) (.seq (.terminal (0 : Fin 2)) (.star .epsilon)) :=
  .seq (.terminal 0) fun h => by cases h

example (n : ℕ) (o : Option (List (Fin 2))) :
    ¬ Evaluates (single .epsilon A).rules (.seq (.terminal 0) (.star .epsilon)) [0] n o := by
  intro h
  generalize hx : [(0 : Fin 2)] = x at h
  cases h with
  | seqSuccess _ h =>
    exact (single .epsilon A).interpretation_is_function.2.2 .epsilon _ 1 (.epsilon _) _ _ h
  | seqLeftFailure h =>
    subst hx
    cases h with
    | terminalFailure h => exact h rfl
  | seqRightFailure _ h =>
    exact (single .epsilon A).interpretation_is_function.2.2 .epsilon _ 1 (.epsilon _) _ _ h

example : ¬ (single .epsilon (.seq (.terminal 0) (.star .epsilon))).WellFormed := by decide +kernel

-- Well-formedness is sufficient for completeness, not necessary: the start expression `ε` handles
-- every input, although the unused rule `A ← A` is left recursive.
example : (single A .epsilon).Complete ∧ ¬ (single A .epsilon).WellFormed :=
  ⟨Grammar.complete_iff.mpr fun x => ⟨1, some [], .epsilon x⟩, by decide +kernel⟩

-- The simulation is an overapproximation: `!0 0` never succeeds, but `!0 0 ⇀ 1`.
example : Simulates (fun _ : Unit => .epsilon)
    (.seq (.not (.terminal (0 : Fin 2))) (.terminal 0)) .one :=
  .seqOneRight (s := .zero) (by decide) (.notZero (.terminalFail 0)) (.terminalOne 0)

private theorem not_success {x p : List (Fin 2)} {n : ℕ}
    (h : Evaluates (single .epsilon A).rules (.not (.terminal 0)) x n (some p)) :
    p = [] ∧ ∃ m, Evaluates (single .epsilon A).rules (.terminal 0) x m none := by
  cases h with
  | notSuccess h => exact ⟨rfl, _, h⟩

example (x p : List (Fin 2)) (n : ℕ) :
    ¬ Evaluates (single .epsilon A).rules (.seq (.not (.terminal 0)) (.terminal 0)) x n
      (some p) := by
  intro h
  cases h with
  | seqSuccess h₁ h₂ =>
    obtain ⟨rfl, _, h₁⟩ := not_success h₁
    cases ((single .epsilon A).interpretation_is_function.2.1 _ _ _ _ _ _ h₁ h₂).2

end Cslib.PEG
