/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Decidability.RAMStructured

/-! # Tests for structured programs of the random-access machine -/

open Cslib.Decidability Cslib.Decidability.RAMCmd

namespace CSLibExtTest.Computability.Decidability.RAMStructured

/-- Writes twice the number in register `1` to register `2`, by a loop that counts register `1`
down to `0`. -/
private def double : RAMCmd :=
  seq (set (.dir 2) (.imm 0) []) (.loop (.dir 1)
    (seq (set (.dir 2) (.dir 2) [(true, .imm 2)]) (set (.dir 1) (.dir 1) [(false, .imm 1)])))

/-- The rules for sequences, loops and programs without loops give the result and the cost. -/
private theorem spec_double (s : ℕ → ℕ) : Spec double s (2 + (9 * s 1 + 2)) fun t ↦
    t 2 = 2 * s 1 := by
  refine (Spec.of_loopFree rfl (Q := fun t ↦ t 1 = s 1 ∧ t 2 = 0) ⟨rfl, rfl⟩).seq ?_
  rintro t ⟨h₁, h₂⟩
  refine (Spec.loop (b := 6) (fun n u ↦ u 1 = n ∧ u 2 + 2 * n = 2 * s 1) ?_
    ⟨h₁, by omega⟩).mono le_rfl ?_
  · rintro n u ⟨hu, hn⟩ hne
    have hne : u 1 ≠ 0 := hne
    refine Spec.of_loopFree rfl ⟨n - 1, by omega, ?_, ?_⟩
    · simp [eval, dest, res, bump, hu]
    · simp [eval, dest, res, bump]
      omega
  · rintro u ⟨n, _, ⟨hu, hn⟩, hz⟩
    have hz : u 1 = 0 := hz
    omega

/-- Writes `1` to register `2` if register `1` holds `0`, and `0` otherwise. -/
private def isZero : RAMCmd := ifz (.dir 1) (set (.dir 2) (.imm 1) []) (set (.dir 2) (.imm 0) [])

-- The machine program made from it decides whether the first input word is `0`.
example (w : List ℕ) :
    RAMAnswersWithin (isZero.compile 0 ++ [.load (.dir 2)]) w (w.getD 0 0 = 0) 8 := by
  refine (Spec.of_loopFree rfl ?_).ramAnswersWithin
  have h : (ramInit (w.length :: w)).regs 1 = w.getD 0 0 := rfl
  rw [← h]
  generalize (ramInit (w.length :: w)).regs = s
  by_cases h₀ : s 1 = 0
  · exact Or.inl ⟨h₀, by simp [isZero, eval, dest, res, h₀]⟩
  · exact Or.inr ⟨h₀, by simp [isZero, eval, dest, res, h₀]⟩

-- Moving the input `5, 6` with room for the variables `0, …, 3`: the words now start at register
-- `6`, and register `0` points to them.
example : (List.range 9).map (ramExecN ((relocate 3).compile 0) 60 (ramInit [2, 5, 6])).regs =
    [6, 4, 9, 0, 0, 0, 5, 6, 0] := by decide +kernel

end CSLibExtTest.Computability.Decidability.RAMStructured
