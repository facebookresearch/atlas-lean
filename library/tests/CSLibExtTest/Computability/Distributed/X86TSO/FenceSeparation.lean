/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.X86TSO.FenceSeparation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-! # Two threads, a competing store, and a load from an unwritten address -/

namespace Cslib.Distributed.X86TSO.FenceTrace.Tests

open EventStructure

-- The occurrence index gives memory order. Only store 2 belongs to the second thread.
private def trace : FenceTrace (Fin 5) Bool Bool ℕ where
  thread i := decide (i = 2)
  action := ![.write (.mem false) 1, .mfence, .write (.mem false) 2,
    .read (.mem false) 2, .read (.mem true) 7]
  initial := fun _ => 7
  po i j := decide (i = 2) = decide (j = 2) ∧ i < j
  mo := (· < ·)
  program :=
    { irrefl := fun _ h => lt_irrefl _ h.2
      trans := fun _ _ _ h g => ⟨h.1.trans g.1, lt_trans h.2 g.2⟩ }
  same_thread _ _ h := h.1
  thread_total _ _ ne eq := (lt_or_gt_of_ne ne).imp (And.intro eq) (And.intro eq.symm)
  memory := inferInstance

private theorem constraints : trace.Constraints where
  read_order _ _ _ _ h := h.2
  write_order _ _ _ _ h := h.2
  fence_order _ _ _ _ := ⟨fun h => h.2, fun h => h.2⟩
  read_value := by
    intro r a v hr
    fin_cases r <;> simp [trace] at hr
    · obtain ⟨rfl, rfl⟩ := hr
      refine Or.inr ⟨2, Or.inl ⟨⟨_, 2, rfl⟩, by simp +decide [trace], rfl⟩, rfl, ?_⟩
      intro t ht
      change t = 2 ∨ t < 2
      fin_cases t <;> first | decide | simp [previousWrites, events, trace] at ht
    · obtain ⟨rfl, rfl⟩ := hr
      refine Or.inl ⟨Set.eq_empty_iff_forall_notMem.mpr ?_, rfl⟩
      intro t
      fin_cases t <;> simp [previousWrites, events, trace, Action.loc]

private theorem separated : trace.Separated := by
  intro s hs r hr hp
  refine ⟨1, rfl, ?_⟩
  fin_cases s <;> simp [memWrites, events, trace] at hs
  all_goals
    fin_cases r <;> simp [memReads, events, trace] at hr
    all_goals simp +decide [trace] at hp ⊢

-- Load 3 returns 2 from store 2 even though store 0 is the last store on its own thread.
-- Load 4 returns 7 because neither thread wrote to its address.
example : trace.SequentiallyConsistent :=
  trace.sequentiallyConsistent_of_separated constraints separated

end Cslib.Distributed.X86TSO.FenceTrace.Tests
