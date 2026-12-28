/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.CoinSchedule
import Mathlib.Tactic

/-! # Composing machine segments on a logical coin stream

The second component of a configuration records the next unread bit. This lets a loop proof
split at a transition boundary without splitting at the same index in the coin word.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine

open _root_.Turing Cslib.Complexity.FOTC.Internal

/-- **One on-demand transition with a coin cursor.** Pass the indexed bit to a consuming step
and increment the cursor. At an idle step pass false and preserve the cursor. -/
def streamStep {S : Type*} (read : S → Bool) (next : S → Bool → S) (r : ℕ → Bool)
    (s : S × ℕ) : S × ℕ :=
  if read s.1 then (next s.1 (r s.2), s.2 + 1) else (next s.1 false, s.2)

/-- **A cursor run agrees with finite-word execution.** After $t$ steps started at cursor $j$,
the control configuration depends only on the next $t$ bits of the stream. -/
theorem onDemand_eq_stream {S : Type*} (read : S → Bool) (next : S → Bool → S) (r : ℕ → Bool)
    (c : S) (j t : ℕ) : onDemand read next c t (fun i => r (j + i)) =
      ((streamStep read next r)^[t] (c, j)).1 := by
  induction t generalizing c j with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, onDemand, streamStep]
    cases read c <;> simp [← ih, Nat.add_comm, Nat.add_left_comm]

/-- **Register-machine stream successor.** Apply one transition of the Boolean-output table,
consuming a logical bit only when filling a guess register. -/
def machineStep {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
    (r : ℕ → Bool) : (Cfg R Bool (CompState R L) x × ℕ) → (Cfg R Bool (CompState R L) x × ℕ) :=
  streamStep readsCoin (fun c b => Cslib.Turing.MultiTapeTM.stepWith (table hR P b) c) r

/-- **A bounded machine segment.** A successor reaches the specified final state from the
specified first state using no more than the indicated number of transitions. -/
def ReachesBy {S : Type*} (step : S → S) (budget : ℕ) (u v : S) : Prop :=
  ∃ k ≤ budget, step^[k] u = v

/-- **Concatenating bounded segments.** The step budgets add at an identical intermediate
state, including its coin cursor when one is present. -/
theorem ReachesBy.trans {S : Type*} {f : S → S} {a b : ℕ} {u v w : S}
    (hu : ReachesBy f a u v) (hv : ReachesBy f b v w) : ReachesBy f (a + b) u w := by
  obtain ⟨i, hi, he⟩ := hu
  obtain ⟨j, hj, hf⟩ := hv
  exact ⟨j + i, by omega, by rw [Function.iterate_add_apply, he, hf]⟩

/-- **Increasing a segment's budget.** Reaching a state before one deadline also reaches it
before every later deadline. -/
theorem ReachesBy.mono {S : Type*} {f : S → S} {a b : ℕ} {u v : S}
    (h : ReachesBy f a u v) (hab : a ≤ b) : ReachesBy f b u v := by
  obtain ⟨i, hi, e⟩ := h
  exact ⟨i, hi.trans hab, e⟩

end Cslib.Complexity.USTCON.Machine
