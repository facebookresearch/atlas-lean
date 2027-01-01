/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.GrowingTapeMachine

/-! Tests of the head boundary, maximality and visits on an infinite run. -/

namespace Cslib.Computability.GrowingTapeMachineTest

open GrowingTapeMachine

private def machine (d : Turing.Dir) : GrowingTapeMachine Bool Bool where
  start := false
  bit := ⟨Bool.not, fun _ _ => Bool.not_inj⟩
  transition _ _ := {(true, true, d)}

example : ((machine .right).initial [false, true]).tape = [some true, some false, none] := rfl

private def first := (machine .left).initial []

-- There is a rule, but no legal left move at the only cell.
example : (machine .left).IsRun first (Stream'.Seq.ofList [first]) := by
  refine ⟨rfl, ?_⟩
  rintro (_ | i) y h
  · have hy : first = y := Option.some.inj h
    subst y
    change ¬ ∃ z, (machine .left).Next first z
    simp [Next, machine, first, initial]
  · simp at h

example : (visitTimes false (Stream'.Seq.ofList [first])).Finite :=
  finite_visitTimes_of_terminates _ ⟨1, rfl⟩

example : (Config.equivInBoundsLBAConfig (Q := Bool) (Γ := Bool)
    ⟨false, [none, some false], 1⟩).val = ⟨false, [none, some false], 1⟩ := rfl

-- Move left from the last cell of a tape with a symbol after a blank.
example : (machine .left).Next ⟨false, [none, some false], 1⟩
    ⟨true, [none, some true, none], 0⟩ :=
  ⟨true, .left, Finset.mem_singleton_self _, rfl, by decide⟩

private def walk : ℕ → Config Bool Bool
  | 0 => (machine .right).initial []
  | i + 1 =>
    let x := walk i
    ⟨true, x.tape.set x.pos.val (some true) ++ [none],
      ⟨x.pos.val + 1, by simp [x.pos.isLt]⟩⟩

private theorem walk_step (i : ℕ) : (machine .right).Next (walk i) (walk (i + 1)) :=
  ⟨true, .right, Finset.mem_singleton_self _, rfl, rfl⟩

example : (walk 1).tape.length = (walk 0).tape.length + 1 := (walk_step 0).tape_length

private theorem walk_run :
    (machine .right).IsRun ((machine .right).initial []) (Stream'.Seq.ofStream walk) := by
  refine ⟨rfl, fun i y h => ?_⟩
  have hy : walk i = y := Option.some.inj h
  subst y
  exact walk_step i

-- A run cannot stop just because it has read the entire input.
example : ¬ (machine .right).IsRun (walk 0) (Stream'.Seq.ofList [walk 0]) := by
  intro h
  exact h.2 0 _ rfl ⟨walk 1, walk_step 0⟩

-- Only the initial term of this infinite run has state false.
example : visitTimes false (Stream'.Seq.ofStream walk) = {0} := by
  ext i
  cases i with
  | zero => exact iff_of_true rfl rfl
  | succ i =>
    change some true = some false ↔ i + 1 = 0
    simp

example : ¬ (machine .right).NonRecurringOn true [] := by
  intro h
  apply (finite_visitTimes_iff_notMem_infOcc true _).mp (h _ walk_run)
  apply Filter.frequently_atTop.mpr
  exact fun n => ⟨n + 1, Nat.le_succ n, rfl⟩

-- Even from a tape unreachable on any word, every step enters state true.
private theorem robust : (machine .right).RobustlyNonRecurring false := by
  intro x r hr
  apply (Set.finite_singleton 0).subset
  rintro (_ | i) hi
  · rfl
  · cases e : r.get? (i + 1) with
    | none => simp [visitTimes, e] at hi
    | some z =>
      obtain ⟨y, hy⟩ := r.ge_stable (Nat.le_succ i) e
      have step := hr.2 i y hy
      rw [e] at step
      obtain ⟨a, d, h, _⟩ := step
      have hz : z.state = true := congrArg Prod.fst (Finset.mem_singleton.mp h)
      simp [visitTimes, e, hz] at hi

example : (machine .right).UniversallyNonRecurring false :=
  fun w => robust ((machine .right).initial w)

end Cslib.Computability.GrowingTapeMachineTest
