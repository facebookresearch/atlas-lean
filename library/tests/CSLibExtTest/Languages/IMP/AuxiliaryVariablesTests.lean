/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.IMP.AuxiliaryVariables

/-!
# Tests for auxiliary-variable erasure

Check structural erasure in nested parallel syntax and the syntactic criterion on dead
reads. Check an enabled atomic await on states that differ on the auxiliary variables.
-/

namespace Cslib.IMP.OwickiGries

private def logs : Set Nat := {x | x = 1 ∨ x = 2}

private instance : DecidablePred (· ∈ logs) :=
  fun x => inferInstanceAs (Decidable (x = 1 ∨ x = 2))

private def ready : BExp := .eq (.var 0) (.const 1)

private theorem no_log_in_live_read : ∀ x ∈ logs, ¬ (AExp.var 0).Occurs x := by
  intro x hx ho
  cases ho
  exact (by decide : 0 ∉ logs) hx

private theorem no_log_in_ready : ∀ x ∈ logs, ¬ ready.Occurs x := by
  intro x hx ho
  cases ho with
  | eqLeft h => exact no_log_in_live_read x hx h
  | eqRight h => cases h

private def body : Program true :=
  .seq (.assign 2 (.var 1)) (.assign 0 (.add (.var 0) (.const 1)))

private def instrumented : Program false :=
  .par (.while ready (.seq (.assign 1 (.var 0)) (.await ready body)))
    (.par (.ite ready (.assign 1 (.var 2)) .skip) (.assign 0 (.const 1)))

private theorem await_auxiliary : (Program.await ready body).Auxiliary logs := by
  refine ⟨no_log_in_ready, Or.inl (by decide), Or.inr ?_⟩
  intro x hx h
  cases h with
  | addLeft h => exact no_log_in_live_read x hx h
  | addRight h => cases h

-- Both directions of logging between auxiliary variables are allowed.
private theorem instrumented_auxiliary : instrumented.Auxiliary logs :=
  ⟨⟨no_log_in_ready, Or.inl (by decide), await_auxiliary⟩,
    ⟨no_log_in_ready, Or.inl (by decide), trivial⟩, Or.inr (by intro _ _ h; cases h)⟩

-- Nested parallel composition, loop and conditional are preserved, as is the await guard.
example : instrumented.erase logs =
    .par (.while ready (.seq .skip (.await ready
      (.seq .skip (.assign 0 (.add (.var 0) (.const 1)))))))
      (.par (.ite ready .skip .skip) (.assign 0 (.const 1))) := rfl

example : ∀ x ∈ logs, ¬ (instrumented.erase logs).Occurs x :=
  (Program.auxiliary_iff_no_occurs_erase instrumented).mp instrumented_auxiliary

example : (instrumented.erase logs).erase logs = instrumented.erase logs :=
  Program.erase_idem instrumented

example : instrumented.erase ∅ = instrumented := Program.erase_empty instrumented

example : (instrumented.erase logs).Auxiliary logs :=
  (Program.auxiliary_erase_iff instrumented).mpr instrumented_auxiliary

-- A read that algebraically cancels is still forbidden on a live right-hand side.
example : ¬ (Program.assign (atomic := false) 0 (.sub (.var 1) (.var 1))).Auxiliary logs :=
  fun h => h.elim (by decide) (fun h' => h' 1 (by decide) (.subLeft .var))

private def deadGuard : BExp := .and (.truth false) (.eq (.var 2) (.const 0))

private theorem dead_guard_occurs : deadGuard.Occurs 2 := .andRight (.eqLeft .var)

-- The right conjunct of a false conjunction contributes occurrences in all three guards.
example : ¬ (Program.ite (atomic := false) deadGuard .skip .skip).Auxiliary logs :=
  fun h => h.1 2 (by decide) dead_guard_occurs

example : ¬ (Program.while deadGuard .skip).Auxiliary logs :=
  fun h => h.1 2 (by decide) dead_guard_occurs

example : ¬ (Program.await deadGuard .skip).Auxiliary logs :=
  fun h => h.1 2 (by decide) dead_guard_occurs

-- A live dependency in an await body is rejected even with a closed guard.
example : ¬ (Program.await (.truth true) (.assign 0 (.var 2))).Auxiliary logs :=
  fun h => h.2.elim (by decide) (fun h' => h' 2 (by decide) .var)

private def start : State := fun _ => 1
private def other : State := Function.update start 1 9
private def observation : State := Function.update other 0 2

-- The original runs a log write before the increment; the erased atomic execution reaches
-- the same visible observation even though its initial log holds a different value.
example : ready.eval other = true ∧
    ∃ v, BigStep (body.erase logs).toCmd other v ∧ ∀ x ∉ logs, v x = observation x := by
  have hagree : ∀ x ∉ logs, start x = other x := by
    intro x hx
    rw [other, Function.update_of_ne (fun he => hx (Or.inl he))]
  apply (Program.await_erase_iff await_auxiliary hagree).mp
  unfold body
  simp only [Program.toCmd_seq, Program.toCmd_assign]
  refine ⟨rfl, _, BigStep.seq (.assign start 2 (.var 1)) (.assign _ 0 _), fun x hx => ?_⟩
  have h2 : x ≠ 2 := fun he => hx (Or.inr he)
  change Function.update (Function.update start 2 1) 0
    ((AExp.add (.var 0) (.const 1)).eval (Function.update start 2 1)) x = observation x
  rw [show (AExp.add (.var 0) (.const 1)).eval (Function.update start 2 1) = 2 from rfl]
  by_cases h0 : x = 0
  · subst x
    simp [observation]
  · rw [observation, Function.update_of_ne h0, Function.update_of_ne h0,
      Function.update_of_ne h2]
    exact hagree x hx

-- A false guard still blocks even after erasure removes the entire body.
private def blocked : Program false := .await (.truth false) (.assign 2 (.var 1))

example : blocked.erase logs = .await (.truth false) .skip := rfl

example : ¬ ((BExp.truth false).eval start = true ∧
    ∃ v, BigStep (Program.skip (atomic := true)).toCmd start v) := by
  simp

end Cslib.IMP.OwickiGries
