/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.ConstantDelayEnumeration
import Mathlib.Tactic.IntervalCases

/-!
# Tests for enumeration with linear preprocessing and constant delay

The timing examples include the end signal and calls made after an update. A two-step
program writes one Boolean word and then marks the answer complete. A loop writes
answers of different lengths before the same delimiter instruction.
-/

public section

namespace CSLibExtTest.ComputerScience.ConstantDelayEnumeration

open Cslib.Databases.Enumeration
open Cslib.Computability.Machines.WordRAM

example : (Transcript.mk (Y := ℕ) [] 43).Dynamic 40 3 :=
  (Transcript.within_nil_iff ..).mpr (by decide)

example : ¬ (Transcript.mk (Y := ℕ) [] 44).Dynamic 40 3 := by
  rw [Transcript.Dynamic, Transcript.within_nil_iff]
  decide

example : ¬ (Transcript.mk [(39, 5)] 41).Dynamic 40 3 := by
  simp [Transcript.Dynamic, Transcript.Within]

example : ¬ (Transcript.mk [(44, 5)] 45).Dynamic 40 3 := by
  simp [Transcript.Dynamic, Transcript.Within]

example : (Transcript.mk [(40, 5), (42, 6)] 44).Within 0 40 2 := by
  simp [Transcript.Within]

example : ¬ (Transcript.mk [(40, 5), (42, 6)] 45).Within 0 40 2 := by
  intro h
  have := h.finish_le (l := [(40, 5)]) (y := 6) (t := 42) rfl
  exact absurd this (by decide)

example : ¬ (Transcript.mk [(1, 5), (2, 5)] 3).Exact {5} := by
  simp [Transcript.Exact]

example : ¬ (Transcript.mk [(1, 5)] 3).Exact {5, 6} := by
  intro h
  have := (h.2 6).mpr (by simp)
  simp at this

private def code : Encoding Unit Bool where
  size := fun _ ↦ 0
  width := fun n ↦ n.log2 + 1
  space := id
  addressable := fun _ ↦ ⟨le_rfl, Nat.lt_log2_self.le⟩
  logarithmic := by
    rw [fineGrainedWidth_iff]
    refine ⟨2, 2, fun n hn ↦ ?_⟩
    have : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr hn
    omega
  input := fun _ _ ↦ 0
  output := ⟨fun b ↦ [b.toNat], by intro x y; cases x <;> cases y <;> decide⟩

private def program : List Instruction := [.literal 0 1, .branch 0 2 2]

private def states (t : ℕ) : State 1 0 where
  pc := t
  reg := if t = 0 then fun _ ↦ 0 else Function.update (fun _ ↦ 0) 0 1
  mem := fun _ ↦ 0

private theorem execution : code.Executes program () 2 states := by
  refine ⟨?_, le_rfl, ?_⟩
  · simp [states, code]
  · intro t ht
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl
    · exact step_literal (states 0) 0 1
    · exact step_branch (states 1) 0 2 2

example : RunsIn program code.width code.space (code.input ()) 2 (states 2) :=
  (code.runsIn_iff_exists_trace ..).mpr ⟨states, execution, rfl⟩

example : DelayClin code (fun _ ↦ ∅) := by
  refine ⟨[], 0, 1, 1, 1, fun _ ↦ ⟨⟨[], 0⟩, ?_, ?_, ?_⟩⟩
  · simp [Transcript.Exact]
  · exact ⟨by decide, states, by simp [Encoding.Executes, states, code], rfl⟩
  · simp [Transcript.within_nil_iff]

example : DelayClin code (fun _ ↦ {false}) := by
  refine ⟨program, 0, 1, 1, 1, fun _ ↦ ⟨⟨[(1, false)], 2⟩, ?_, ?_, ?_⟩⟩
  · simp [Transcript.Exact]
  · exact ⟨by decide, states, execution, rfl⟩
  · simp [Transcript.Within, code]

-- Register zero contains zero at the write, even though it later becomes one.
example : ¬ code.Produces program 0 1 () ⟨[(1, true)], 2⟩ := by
  rintro ⟨_, s, ⟨h0, _⟩, h⟩
  simp [show List.range 2 = [0, 1] from rfl, h0, show code.output true = [1] from rfl] at h

-- The first input word counts down. Each subtraction outputs one zero word.
private def words : Encoding (BitVec 2) (List ℕ) where
  size := fun _ ↦ 2
  width := code.width
  space := code.space
  addressable := code.addressable
  logarithmic := code.logarithmic
  input := fun n _ ↦ n
  output := Function.Embedding.refl _

private def repeatProgram : List Instruction :=
  [.load 1 0, .literal 2 1, .compute 1 .sub 1 2, .branch 1 4 2, .branch 0 5 5]

private def path (n : BitVec 2) (t : ℕ) : State 2 2 :=
  let r := Function.update (fun _ : ℕ ↦ (0 : BitVec 2)) 1 n
  let u := Function.update r 2 1
  let v := Function.update u 1 (n - 1)
  let w := Function.update v 1 (n - 2)
  let z := if n = 1 then v else w
  let steps := [(0, fun _ ↦ 0), (1, r), (2, u), (3, v)] ++
    (if n = 1 then [] else [(2, v), (3, w)]) ++ [(4, z), (5, z)]
  let q := steps[t]?.getD (5, z)
  ⟨q.1, q.2, fun _ ↦ n⟩

example : words.Produces repeatProgram 2 4 1 ⟨[(4, [0])], 5⟩ ∧
    words.Produces repeatProgram 2 4 2 ⟨[(6, [0, 0])], 7⟩ := by
  refine ⟨⟨by decide, path 1, ⟨by simp [words, code, path], le_rfl, ?_⟩, rfl⟩,
    ⟨by decide, path 2, ⟨by simp [words, code, path], le_rfl, ?_⟩, rfl⟩⟩
  all_goals
    intro t ht
    simp only at ht
    change (repeatProgram[_]?).bind (fun i ↦ @step 2 2 i _) = _
    interval_cases t <;> simp [repeatProgram, path, step_load, step_literal, step_compute,
      step_branch] <;> rfl

end CSLibExtTest.ComputerScience.ConstantDelayEnumeration
