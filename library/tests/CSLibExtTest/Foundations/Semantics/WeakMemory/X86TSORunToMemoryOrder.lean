/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.WeakMemory.X86TSORunToMemoryOrder

/-! # Tests of propagation order on an empty run and a two-thread run with repeated stores -/

namespace Cslib.Semantics.WeakMemory.X86TSO.MemoryOrder.Tests

example {V : Type} (mem : ℕ → V) : IsMemoryOrder mem ([] : List (Label Empty ℕ V)) := by
  have h := run_to_memory_order (mem := mem) (T := Empty) .refl (by simp)
  exact h.2 [] ⟨by simp, _, .refl, fun _ => rfl⟩

private def trace : List (Label Bool ℕ ℕ) :=
  [.write false 0 1, .write false 0 2, .write true 0 3, .read true 1 0, .flush true,
    .mfence true, .read true 0 3, .read false 0 2, .write false 0 2]

private def tail : List (Label Bool ℕ ℕ) := [.flush false, .flush false, .flush false]

-- The last two stores by false have identical labels but distinct propagation times.
example : [0, 1, 2, 3, 5, 6, 7, 8].map (time (trace ++ tail)) = [9, 10, 4, 3, 5, 6, 7, 11] := by
  decide

-- Before completion the missing flush has the out-of-bounds timestamp, not a real step.
example : time trace 0 = trace.length := by decide

example : ¬ ∃ p, Executes (trace ++ tail) p 4 := by
  simp [Executes, trace, tail]

private def initial : ℕ → ℕ := fun _ => 0

private def buffered : State Bool ℕ ℕ where
  memory := Function.update initial 0 3
  buffers := fun p => if p then [] else [(0, 1), (0, 2), (0, 2)]
  lockOwner := none

-- Thread true sees both the initial value at 1 and its propagated value at 0. Thread false
-- still forwards its second store to 0 over that propagated value before the final enqueue.
private theorem ordered : IsMemoryOrder initial (trace ++ tail) := by
  have run : (abstractMachine Bool ℕ ℕ).MTr ⟨initial, fun _ => [], none⟩ trace buffered := by
    refine .stepL (Step.write _ _ _ _) (.stepL (Step.write _ _ _ _) (.stepL
      (Step.write _ _ _ _) ?_))
    refine .stepL (Step.readMemory (.inl rfl) rfl) ?_
    refine .stepL (Step.flush (a := 0) (value := 3) (tail := []) (.inl rfl) rfl) ?_
    refine .stepL (Step.mfence rfl) (.stepL (Step.readMemory (.inl rfl) rfl) ?_)
    refine .stepL (Step.readBuffer (.inl rfl) rfl) (.stepL (Step.write _ _ _ _) ?_)
    rw [LTS.MTr.nil_iff]
    unfold buffered
    congr 1
    funext p
    cases p <;> rfl
  have drain : Drains buffered tail := by
    refine ⟨by simp [tail], _,
      .stepL (Step.flush (a := 0) (value := 1) (tail := [(0, 2), (0, 2)]) (.inl rfl) rfl)
        (.stepL (Step.flush (a := 0) (value := 2) (tail := [(0, 2)]) (.inl rfl) rfl)
          (.stepL (Step.flush (a := 0) (value := 2) (tail := []) (.inl rfl) rfl) .refl)), ?_⟩
    intro p
    cases p <;> rfl
  exact (run_to_memory_order run (by simp [trace])).2 tail drain

example : Latest (trace ++ tail) 0 0 2
    (fun j q => time (trace ++ tail) j < 7 ∨ q = false ∧ j < 7) :=
  ordered.loads (i := 7) rfl

end Cslib.Semantics.WeakMemory.X86TSO.MemoryOrder.Tests
