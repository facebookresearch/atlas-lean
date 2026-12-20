/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.UniversalDecision
public meta import CSLibExt.Computability.Automata.Register.UniversalDecision

/-!
# Tests for the URA universality decision procedure

The `#guard` checks run the computable decision procedure `FinRA.decideUniversal` (and its
variant with an explicit truncation bound) on concrete automata over the unrestricted atoms `ℕ`.
The `example`s check the semantics of the same automata independently of the procedure.
-/

namespace Cslib.Automata.Register.UniversalDecision.Tests

open Cslib.Automata.Register

/-! ### A universal URA with dead configurations -/

/-- Control states: the accepting loop `p` and a dead state `d` without outgoing rules. -/
private inductive DeadState
  | p
  | d
  deriving DecidableEq

private instance : Fintype DeadState := ⟨{.p, .d}, by intro x; cases x <;> simp⟩

/-- A one-register automaton accepting every word by looping in `p` and storing each atom; reading
the stored atom again may additionally move to the dead state `d`. -/
private def exDead : FinRA Unit DeadState 1 where
  init := {.p}
  accept := {.p}
  rules :=
    [⟨.p, (), .top, some 0, .p⟩,
     ⟨.p, (), .eq none (some 0), none, .d⟩]

-- Reading the stored atom reaches two configurations, one of them dead.
#guard (exDead.next ⟨.p, fun _ => some 0⟩ ((), 0)).card == 2
#guard exDead.nonemptyB ⟨.p, fun _ => some 0⟩
#guard !exDead.nonemptyB ⟨.d, fun _ => some 0⟩
-- The procedure answers `true`; dead configurations are filtered, so bound `1` already suffices.
#guard exDead.decideUniversal
#guard exDead.decideUniversalWith 1

/-- Independent check: `exDead` accepts every word. -/
example : exDead.toRA.language = Set.univ := by
  refine Set.eq_univ_of_forall fun w => ?_
  have hrun : ∀ (w : List (Unit × ℕ)) (c : Config DeadState ℕ 1), c.state = .p →
      ∃ c', exDead.toRA.Run c w c' ∧ c'.state = .p := by
    intro w
    induction w with
    | nil => exact fun c hc => ⟨c, .nil _, hc⟩
    | cons a w ih =>
      intro c hc
      obtain ⟨c', hr, hc'⟩ := ih ⟨.p, Config.update c.regs (some 0) a.2⟩ rfl
      refine ⟨c', .cons ⟨⟨.p, (), .top, some 0, .p⟩, by simp [FinRA.toRA, exDead], hc.symm, rfl,
        rfl, ⟨by simp [QFFormula.usedRegs], trivial⟩, rfl⟩ hr, hc'⟩
  obtain ⟨c', hr, hc'⟩ := hrun w (Config.init .p) rfl
  exact ⟨c', ⟨.p, by simp [FinRA.toRA, exDead], hr⟩, by simp [FinRA.toRA, exDead, hc']⟩

/-! ### A nonuniversal deterministic automaton with a dead sink -/

/-- Control states: initial `i`, the main loop `s`, and a dead sink `d` with a self-loop. -/
private inductive RepState
  | i
  | s
  | d
  deriving DecidableEq

private instance : Fintype RepState := ⟨{.i, .s, .d}, by intro x; cases x <;> simp⟩

/-- A one-register DRA accepting the words with no two consecutive equal atoms. -/
private def exNoRepeat : FinRA Unit RepState 1 where
  init := {.i}
  accept := {.i, .s}
  rules :=
    [⟨.i, (), .top, some 0, .s⟩,
     ⟨.s, (), .neg (.eq none (some 0)), some 0, .s⟩,
     ⟨.s, (), .eq none (some 0), none, .d⟩,
     ⟨.d, (), .top, none, .d⟩]

-- The dead sink has an empty configuration language although it has outgoing rules.
#guard !exNoRepeat.nonemptyB ⟨.d, fun _ => some 0⟩
#guard exNoRepeat.nonemptyB ⟨.s, fun _ => some 5⟩
-- The procedure answers `false`.
#guard !exNoRepeat.decideUniversal

/-- Independent check: `exNoRepeat` rejects the word `(•, 0) (•, 0)`, so it is not universal. -/
example : exNoRepeat.toRA.language ≠ Set.univ := by
  intro h
  have hw : [((), 0), ((), 0)] ∈ exNoRepeat.toRA.language := h ▸ Set.mem_univ _
  obtain ⟨c, ⟨q, hq, hr⟩, hacc⟩ := hw
  have hq' : q = .i := by simpa [FinRA.toRA, exNoRepeat] using hq
  subst hq'
  have hn₁ : exNoRepeat.next (Config.init .i) ((), 0) = {⟨.s, fun _ => some 0⟩} := by decide
  have hn₂ : exNoRepeat.next ⟨.s, fun _ => some 0⟩ ((), 0) = {⟨.d, fun _ => some 0⟩} := by
    decide
  rcases hr with _ | ⟨hs₁, hr⟩
  have h₁ := FinRA.mem_next.mpr hs₁
  rw [hn₁, Finset.mem_singleton] at h₁
  subst h₁
  rcases hr with _ | ⟨hs₂, hr⟩
  have h₂ := FinRA.mem_next.mpr hs₂
  rw [hn₂, Finset.mem_singleton] at h₂
  subst h₂
  rcases hr with _ | ⟨_, _⟩
  simp [FinRA.toRA, exNoRepeat] at hacc

/-! ### Overflow below the bound of Corollary 1 -/

/-- Control states of a universal URA with two initial configurations alive at once. -/
private inductive TwoState
  | a
  | a'
  | b
  | b'
  deriving DecidableEq

private instance : Fintype TwoState := ⟨{.a, .a', .b, .b'}, by intro x; cases x <;> simp⟩

/-- `a` accepts the words starting with label `true`; `b` accepts the empty word and the words
starting with label `false`. -/
private def exTwo : FinRA Bool TwoState 1 where
  init := {.a, .b}
  accept := {.a', .b, .b'}
  rules :=
    [⟨.a, true, .top, none, .a'⟩,
     ⟨.a', true, .top, none, .a'⟩,
     ⟨.a', false, .top, none, .a'⟩,
     ⟨.b, false, .top, none, .b'⟩,
     ⟨.b', true, .top, none, .b'⟩,
     ⟨.b', false, .top, none, .b'⟩]

#guard exTwo.startSet.card == 2
-- With the bound of Corollary 1 the procedure answers `true`.
#guard exTwo.decideUniversal
-- With bound `1` the truncated powerset automaton overflows at once: only soundness of a
-- positive answer holds for bounds below `universalBound`.
#guard exTwo.truncStart 1 == none
#guard !exTwo.decideUniversalWith 1

end Cslib.Automata.Register.UniversalDecision.Tests
