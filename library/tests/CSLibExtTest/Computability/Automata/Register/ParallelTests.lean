/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Computability.Automata.Register.Parallel
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace Cslib.Automata.Register.ParallelTests

open ParallelRegisterAutomaton

-- The first register is empty, and the third differs from the input.
private def copyPair : ParallelRule Unit 3 1 :=
  ⟨0, (), .and (.eq (some 1) (some 0)) (.neg (.eq (some 3) none)), {0, 1}, 0⟩

example : copyPair.Holds ![none, some 2, some 7] 8 := ⟨rfl, by change some (7 : ℕ) ≠ some 8; decide⟩

example : ¬ copyPair.Holds ![none, some 2, some 7] 7 := fun h => h.2 rfl

private def machine : ParallelRegisterAutomaton Unit ℕ 3 1 where
  init := {0}
  accept := {0}
  rules := {copyPair}

example : (⟨0, ![some 8, some 8, some 7]⟩ : Config (Fin 1) ℕ 3) ∈
    machine.toNFA.step ⟨0, ![none, some 2, some 7]⟩ ((), 8) := by
  refine ⟨copyPair, Finset.mem_singleton_self _, rfl, rfl,
    ⟨rfl, by change some (7 : ℕ) ≠ some 8; decide⟩, Config.ext rfl ?_⟩
  funext i
  fin_cases i <;> rfl

-- A partial deterministic machine can accept the empty word with no rules or registers.
private def emptyWord : ParallelRegisterAutomaton Unit ℕ 0 1 where
  init := {0}
  accept := {0}
  rules := ∅

example : [] ∈ emptyWord.toNFA.accepts :=
  ⟨Config.init 0, rfl, 0, rfl, rfl⟩

example : [((), 7)] ∉ emptyWord.toNFA.accepts := by
  rintro ⟨c, _, hc⟩
  obtain ⟨d, _, t, ht, _⟩ := NFA.mem_stepSet.mp hc
  exact Finset.notMem_empty t ht

example : IsDRALanguageWithAtMost 0 emptyWord.toNFA.accepts := by
  refine ⟨0, le_rfl, 1, emptyWord, ⟨⟨0, rfl, fun _ h => h⟩, ?_⟩, rfl⟩
  intro t ht
  exact (Finset.notMem_empty t ht).elim

-- A rule writing an already equal value still has a different write set from a no-op.
private def repeatWrite : ParallelRule Unit 1 1 := ⟨0, (), .eq (some 1) none, {0}, 0⟩
private def skipWrite : ParallelRule Unit 1 1 := ⟨0, (), .top, ∅, 0⟩

example (A : ParallelRegisterAutomaton Unit ℕ 1 1) (ht : repeatWrite ∈ A.rules)
    (hu : skipWrite ∈ A.rules) : ¬ A.IsDeterministic := by
  intro h
  have he := h.2 repeatWrite ht skipWrite hu rfl rfl ⟨fun _ => some 4, 4, rfl, trivial⟩
  exact Finset.singleton_ne_empty _ he.1

end Cslib.Automata.Register.ParallelTests
