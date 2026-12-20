/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Parallel.CommonCRCWTime

/-!
# Tests for common CRCW time, work and register updates
-/

namespace CSLibExtTest.Parallel.CommonCRCWTime

open Cslib.Parallel.PRAM

private def inc (_ : Unit) (regs : ℕ → ℕ) := Function.update regs 0 (regs 0 + 1)

-- Reading, incrementing and writing take three rounds. Only one processor increments.
example : ∃ out final time work,
    CommonCRCWRun (p := 2) inc
      [fun _ _ => some (.read 4 0),
       fun i _ => if i = 0 then some (.localOp ()) else none,
       fun i r => if i = 0 ∧ r 0 = 5 then some (.write 0 8) else none]
      id (fun _ _ => 0) out final time work ∧
    out 8 = 5 ∧ out 4 = 4 ∧ final 1 0 = 4 ∧ time = 3 ∧ work = 4 := by
  refine ⟨_, _, _, _, .cons rfl ?_ (.cons rfl ?_ (.cons rfl ?_ (.nil (by decide) _ _))), ?_⟩
  · intro a i hi
    simp [writers] at hi
  · intro a i hi
    simp [writers] at hi
  · intro a i hi j hj
    have hi0 : i = 0 := by
      by_contra h
      simp [writers, h] at hi
    have hj0 : j = 0 := by
      by_contra h
      simp [writers, h] at hj
    rw [hi0, hj0]
  · decide

-- Two readers see the old word while two writers agree on a new one. Idle time costs no work.
example : ∃ out final time work,
    CommonCRCWRun (p := 4) inc
      [fun i _ => if i.val < 2 then some (.read 0 1) else some (.write 0 0),
       fun _ _ => none] (fun _ => 3) (fun _ _ => 7) out final time work ∧
    out 0 = 7 ∧ out 1 = 3 ∧ final 0 1 = 3 ∧ final 1 1 = 3 ∧ final 0 0 = 7 ∧
      time = 2 ∧ work = 4 := by
  refine ⟨_, _, _, _, .cons rfl ?_ (.cons rfl ?_ (.nil (by decide) _ _)), ?_⟩
  · intro a i _ j _
    simp only [writeVal]
    split <;> split <;> rfl
  · intro a i hi
    simp [writers] at hi
  · decide

-- Unequal writes have no legal run, even though priority resolution alone would give a word.
example (out : ℕ → ℕ) (final : Fin 2 → ℕ → ℕ) (time work : ℕ) :
    ¬ CommonCRCWRun inc [fun _ _ => some (.write 0 0)] (fun _ => 0)
      (fun i _ => i.val) out final time work := by
  intro run
  cases run with
  | cons hw legal _ =>
    rw [hw] at legal
    exact absurd (legal 0 0 (by decide) 1 (by decide)) (by decide)

example (mem : ℕ → ℕ) (regs : Fin 0 → ℕ → ℕ) :
    ¬ CommonCRCWRun inc [] mem regs mem regs 0 0 := by
  intro run
  cases run with
  | nil hp => exact (Nat.lt_irrefl 0) hp

#print axioms Cslib.Parallel.PRAM.UnitOp
#print axioms Cslib.Parallel.PRAM.CommonCRCWRun

end CSLibExtTest.Parallel.CommonCRCWTime
