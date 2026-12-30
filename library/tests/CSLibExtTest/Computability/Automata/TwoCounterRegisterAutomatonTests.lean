/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Computability.Automata.TwoCounterRegisterAutomaton
import Mathlib.Tactic.NormNum.Basic

/-! # Tests for the register automaton of a two-counter machine

A two-state machine that moves from state `1` to state `2` without touching its counters has the
one-transition computation from `(1, 0, 0)` to `(2, 0, 0)`, so its last state is reachable. Its
register automaton gives `⊥` rank `0` and every transition rank `1`, has six registers, and after
reading `⊥` and then any one transition its step counter holds `1` and its zero-test register
holds `x - 1`. Its polynomial `E_1` is `x - 2`, and with one state `E_1` is `1`.
-/

namespace CSLibExtTest.Computability.Automata.TwoCounterRegisterAutomaton

open Polynomial Cslib.BottomUpRegisterAutomataWanted

/-- A two-state machine that moves to the state `2`, standing as `1 : Fin 2`, and leaves both
counters unchanged. -/
def toTwo : TwoCounterMachine where
  n := 2
  one_le_n := by decide
  δ _ := (1, 0, 0)
  dec_fst _ h := by cases h
  dec_snd _ h := by cases h

/-- The state `1` of `toTwo`, as `0 : Fin 2`. -/
def first : Fin toTwo.n := ⟨0, by decide⟩

/-- The transition named `(first, false, false)` alone is a computation of `toTwo` from
`(1, 0, 0)` that ends in `(2, 0, 0)`. -/
theorem toTwo_computation :
    toTwo.Computation [(first, false, false)] (⟨1, by decide⟩, 0, 0) := by
  rw [TwoCounterMachine.computation_iff]
  refine Cslib.LTS.MTr.single _ ((toTwo.lts_tr _ _ _).2 ?_)
  exact ⟨rfl, ⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩, rfl,
    by simp [toTwo, TwoCounterMachine.init], by simp [toTwo, TwoCounterMachine.init]⟩

/-- The last state of `toTwo` is reachable from its state `1`. -/
example : toTwo.LastReachable :=
  ⟨_, _, toTwo_computation, rfl⟩

/-- The symbol `⊥` has rank `0` and every transition has rank `1`; there are six registers. -/
example : toTwo.registerAutomaton.rank none = 0 ∧
    (∀ x, toTwo.registerAutomaton.rank (some x) = 1) ∧
    toTwo.registerAutomaton.registers = 6 :=
  ⟨rfl, fun _ => rfl, rfl⟩

/-- After reading `⊥` and then any one transition `x`, the automaton reaches a register tuple in
which the step counter `r₊` holds `1` and the zero-test register `r_z` holds `x - 1`. -/
example (x : Fin toTwo.n × Bool × Bool) : ∃ rs, toTwo.registerAutomaton.Reaches
    (WType.mk (some x) fun _ => WType.mk none Fin.elim0) () rs ∧
    rs ⟨3, by decide⟩ = 1 ∧ rs ⟨4, by decide⟩ = X - 1 := by
  have hleaf : toTwo.registerAutomaton.Reaches (WType.mk none Fin.elim0) ()
      ![1, 0, 0, 0, 1, 1] :=
    BottomUpRegisterAutomaton.Reaches.step (M := toTwo.registerAutomaton) none
      ⟨Fin.elim0, (), fun _ => ![1, 0, 0, 0, 1, 1], fun _ => ⟨.var (Sum.inl _), fun _ => rfl⟩⟩
      (Set.mem_singleton _) Fin.elim0 Fin.elim0 (fun i => i.elim0)
  refine ⟨_, BottomUpRegisterAutomaton.Reaches.step (M := toTwo.registerAutomaton)
    (some x)
    ⟨fun _ => (), (), toTwo.update x, TwoCounterMachine.update_isPolynomialTuple toTwo x⟩
    (Set.mem_singleton _) (fun _ => WType.mk none Fin.elim0) (fun _ => ![1, 0, 0, 0, 1, 1])
    (fun _ => hleaf), ?_, ?_⟩
  · change TwoCounterMachine.update toTwo x
      (fun p => (![1, 0, 0, 0, 1, 1] : Fin 6 → ℚ[X]) p.2) (3 : Fin 6) = 1
    simp [TwoCounterMachine.update]
  · change TwoCounterMachine.update toTwo x
      (fun p => (![1, 0, 0, 0, 1, 1] : Fin 6 → ℚ[X]) p.2) (4 : Fin 6) = X - 1
    simp [TwoCounterMachine.update]

/-- For `toTwo`, the polynomial `E_1` is `x - 2`. -/
example : toTwo.E first = X - C 2 := by
  rw [TwoCounterMachine.E_def]
  have h : (Finset.univ.erase first : Finset (Fin toTwo.n)) = {⟨1, by decide⟩} := by decide
  rw [h, Finset.prod_singleton]
  norm_num

/-- With a single state, the polynomial `E_1` is `1`. -/
example (M : TwoCounterMachine) (hn : M.n = 1) (i : Fin M.n) : M.E i = 1 :=
  M.E_eq_one hn i

end CSLibExtTest.Computability.Automata.TwoCounterRegisterAutomaton
