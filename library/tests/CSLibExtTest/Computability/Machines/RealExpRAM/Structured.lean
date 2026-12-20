/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.RealExpRAM.Structured

/-! # Checks for structured programs of the real RAM -/

@[expose] public section

namespace CSLibExtTest.Computability.Machines.RealExpRAM.Structured

open Cslib.Computability.RealExpRAM Prog

/-- A conditional compiles to its test, its `then` branch, a jump over its `else` branch, and
its `else` branch, with absolute targets. -/
example : (Prog.ite 0 1 (.op (.literal 2 5)) (.op (.literal 2 6))).toCode =
    [.branchLE 0 1 1 3, .literal 2 5, .branchLE 0 0 4 4, .literal 2 6, .halt] := rfl

/-- A loop compiles to its test, its body and a jump back to the test. -/
example : (Prog.loop 0 1 (.op (.add 0 0 2))).toCode =
    [.branchLE 0 1 1 3, .add 0 0 2, .branchLE 0 0 0 0, .halt] := rfl

/-- One instruction runs in one step, and its halt costs one more: the run with fuel `1` does
not halt yet. -/
example (mem : ℕ → ℝ) :
    run (Prog.op (.literal 0 7)).toCode 1 0 mem = none ∧
      run (Prog.op (.literal 0 7)).toCode 2 0 mem = some (Function.update mem 0 7) := by
  refine ⟨by simp [toCode, compile, run], ?_⟩
  exact Exec.run_toCode (c := 1) (Exec.op (by simp [Instruction.apply]))

/-- A counting loop adding word `2` to word `3` four times: with word `5` holding `3` and word
`1` holding `1`, it ends with word `3` raised by `4 * mem 2`, within `4 * (1 + 3) + 2`
instructions. -/
example (mem : ℕ → ℝ) (h1 : mem 1 = 1) (h5 : mem 5 = 3) :
    Spec (forLoop 4 5 1 (.op (.add 3 3 2))) mem (4 * (1 + 3) + 2)
      (fun m => m 3 = mem 3 + 4 * mem 2) := by
  refine (Spec.forLoop (i := 4) (lim := 5) (one := 1) 4 1
    (fun t m => m 3 = mem 3 + t * mem 2 ∧ m 2 = mem 2) (by norm_num) (by norm_num) ?_
    (by rw [h5]; norm_num) h1 ?_).mono le_rfl fun m ⟨⟨h, _⟩, _⟩ => by rw [h]; norm_num
  · intro t _ m ⟨h3, h2⟩ hi hl ho
    refine Spec.add ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact hi
    · rw [Function.update_of_ne (by norm_num)]; exact hl
    · rw [Function.update_of_ne (by norm_num)]; exact ho
    · rw [Function.update_of_ne (by norm_num), Function.update_self, h3, h2]; push_cast; ring
    · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]; exact h2
  · simp

/-- The primed rules name the final memory: writing `2` to word `0` and then adding word `0` to
itself in word `1` ends with word `1` holding `4`, within two instructions. -/
example (mem : ℕ → ℝ) :
    Spec (.seq (iLit 0 2) (iAdd 1 0 0)) mem (1 + 1) (fun m => m 1 = 4 ∧ Keeps (· ≤ 1) mem m) := by
  refine Spec.seq (Spec.lit' 0 2 mem) fun m₁ e₁ => ?_
  refine (Spec.add' 1 0 0 m₁).mono le_rfl fun m₂ e₂ => ?_
  subst e₁ e₂
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [Function.update_self]
    norm_num
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-- The Boolean words are `0` and `1`. -/
example : bv true = 1 ∧ bv false = 0 := by simp [bv]

/-- The structured programs of the examples above contain no `exp` instruction. -/
example : (forLoop 4 5 1 (.op (.add 3 3 2))).noExp = true := rfl

end CSLibExtTest.Computability.Machines.RealExpRAM.Structured
