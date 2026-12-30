/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.ThreeCounterReachability
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace ThreeCounterReachabilityTest

open Cslib Cslib.ThreeCounterMachine

-- The entry instruction increments counter 1 and halts. At label 1 a zero test can loop.
private def machine : ThreeCounterMachine (Fin 3) where
  entry := 0
  halt := 2
  instruction q _ := if q = 0 then .inc 1 2 else .jzdec 0 1 0

example : machine.Step (0, ![4, 1, 7]) (2, ![4, 2, 7]) := by
  refine ⟨by decide, ?_⟩
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> rfl

example : machine.Step (1, ![4, 1, 7]) (0, ![3, 1, 7]) := by
  refine ⟨by decide, ?_⟩
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> rfl

example : ¬ machine.Step (2, 0) (2, 0) := by
  rintro ⟨h, -⟩
  exact h rfl

example : ∃! y, machine.Step (1, ![0, 3, 1]) y := by
  refine ⟨(1, ![0, 3, 1]), ⟨by decide, rfl⟩, ?_⟩
  rintro y ⟨_, rfl⟩
  rfl

example : ∃ i, (1, i) ∈ machine.program ∧
    (1, ![0, 3, 1]) = execute ![0, 3, 1] i := by
  have h : machine.Step (1, ![0, 3, 1]) (1, ![0, 3, 1]) := ⟨by decide, rfl⟩
  obtain ⟨i, hi, he⟩ := (machine.step_iff_mem_program _ _).mp h
  refine ⟨i, hi, ?_⟩
  cases i <;> simp only [execute, funext (Function.update_apply _ _ _)] <;> exact he

-- No infinite run starts at entry, but a bounded run from label 1 never visits entry.
example : ¬ machine.IsBoundedStronglyCyclic := by
  intro cyclic
  let u : ℕ → CounterMachine.Configuration (Fin 3) 3 := fun _ ↦ (1, ![0, 3, 1])
  have run : machine.IsRun u := fun _ ↦ ⟨(by decide : (1 : Fin 3) ≠ 2), rfl⟩
  have bound : IsSpaceBounded u := by
    refine ⟨4, fun t i ↦ ?_⟩
    fin_cases i <;> decide
  have visits := cyclic u run bound
  exact visits (Set.Finite.subset Set.finite_empty fun _ h ↦
    False.elim ((by decide : (1 : Fin 3) ≠ 0) h))

-- Each individual triple is bounded, but there is no uniform strict bound.
example : ¬ IsSpaceBounded (fun t ↦ (true, ![0, 0, t])) := by
  rintro ⟨K, bound⟩
  exact Nat.lt_irrefl K (bound K 2)

example : Relation.ReflTransGen machine.Step (machine.entry, 0) (machine.entry, 0) := .refl

-- Starting with a nonzero first counter rules out the zero-step reset. The next label is halt.
example : ¬ machine.IsZeroInitializing := by
  intro reset
  rcases (reset ![1, 0, 0]).cases_head with eq | ⟨_, ⟨_, rfl⟩, rest⟩
  · exact Nat.one_ne_zero (congrArg (fun x ↦ x.2 0) eq)
  · rcases rest.cases_head with eq | ⟨_, ⟨h, _⟩, _⟩
    · exact (by decide : (2 : Fin 3) ≠ 0) (congrArg Prod.fst eq)
    · exact h rfl

end ThreeCounterReachabilityTest
