/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Parallel.CommonCRCWOr

/-!
# Tests for the constant-time OR on a common CRCW PRAM
-/

namespace CSLibExtTest.Parallel.CommonCRCWOr

open Cslib.Parallel.PRAM

private theorem run_unique {A I : Type*} {p : ℕ} {eval : I → (ℕ → A) → ℕ → A}
    {schedule : List (Fin p → (ℕ → A) → Option (UnitOp I))} {mem out out' : ℕ → A}
    {regs final final' : Fin p → ℕ → A} {time time' work work' : ℕ}
    (h : CommonCRCWRun eval schedule mem regs out final time work)
    (h' : CommonCRCWRun eval schedule mem regs out' final' time' work') :
    out = out' ∧ time = time' := by
  induction h generalizing time' work' with
  | nil => cases h'; exact ⟨rfl, rfl⟩
  | cons hw _ _ ih =>
    cases h' with
    | cons hw' _ tail =>
      subst hw hw'
      exact ⟨(ih tail).1, congrArg (· + 1) (ih tail).2⟩

variable {I : Type*} (eval : I → (ℕ → Bool) → ℕ → Bool)

-- The contents at the start determine the time and the final memory, so every run gives the OR.
example {n : ℕ} (hn : 0 < n) (mem out : ℕ → Bool) (regs final : Fin n → ℕ → Bool)
    (hmem : mem n = false) (time work : ℕ)
    (h : CommonCRCWRun eval
      [fun i _ => some (.read i 0), fun _ r => if r 0 then some (.write 0 n) else none]
      mem regs out final time work) :
    time = 2 ∧ (out n = true ↔ ∃ i : Fin n, mem i = true) := by
  obtain ⟨_, _, _, run, hout⟩ := exists_commonCRCWRun_or eval hn mem regs hmem
  obtain ⟨rfl, rfl⟩ := run_unique run h
  exact ⟨rfl, hout⟩

-- On the bits 0, 1, 1 two processors write to the output cell at once.
example : ∃ out final work, CommonCRCWRun (p := 3) eval
    [fun i _ => some (.read i 0), fun _ r => if r 0 then some (.write 0 3) else none]
    (fun a => a == 1 || a == 2) (fun _ _ => false) out final 2 work ∧ out 3 = true := by
  obtain ⟨out, final, work, run, hout⟩ := exists_commonCRCWRun_or eval (n := 3) (by decide)
    (fun a => a == 1 || a == 2) (fun _ _ => false) rfl
  exact ⟨out, final, work, run, hout.2 ⟨1, rfl⟩⟩

-- The output cell must start at 0: from 1 it ends at 1 although the only input bit is 0.
example : ∃ out final work, CommonCRCWRun (p := 1) eval
    [fun i _ => some (.read i 0), fun _ r => if r 0 then some (.write 0 1) else none]
    (fun a => a == 1) (fun _ _ => false) out final 2 work ∧ out 1 = true := by
  refine ⟨_, _, _, .cons rfl ?_ (.cons rfl ?_ (.nil (by decide) _ _)), ?_⟩
  · simp [CommonLegal, writers]
  · simp [CommonLegal, writers]
  · rw [stepCRCW_of_no_writer _ (by simp), stepCRCW_of_no_writer _ (by simp)]
    rfl

#print axioms exists_commonCRCWRun_or

end CSLibExtTest.Parallel.CommonCRCWOr
