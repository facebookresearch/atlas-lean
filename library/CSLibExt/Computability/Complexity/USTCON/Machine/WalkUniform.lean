/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.Layout

/-! # Uniform control flow of the assembled walk

Every operation and guard of the assembled walk is uniform in its continuation labels: changing
them changes jump destinations, not the data read or written. This establishes the uniformity
premise for timed block simulation of the entire program.
-/

public section

namespace Cslib.Complexity.USTCON.Machine
open Blocks

private theorem uniform_series {bs : List Block} : (series bs).Uniform ↔ ∀ b ∈ bs, b.Uniform := by
  induction bs with
  | nil => simp [series, nop, Code.Uniform, UniformOp, relabelInst]
  | cons b bs ih => cases bs with
    | nil => simp [series]
    | cons c cs => simpa only [series, Code.Uniform, List.forall_mem_cons] using Iff.and Iff.rfl ih

private theorem uniform_clear (a : Reg) : (clear a).Uniform := by intro Q y n; rfl
private theorem uniform_copy (a b : Reg) : (copy a b).Uniform := by intro Q y n; rfl
private theorem uniform_inc (a : Reg) : (inc a).Uniform := by intro Q y n; rfl
private theorem uniform_guess (a : Reg) : (guess a).Uniform := by intro Q y n; rfl
private theorem uniform_stop (b : Bool) : (stop b).Uniform := by cases b <;> intro Q y n <;> rfl
private theorem uniform_move (b : Bool) : (move b).Uniform := by cases b <;> intro Q y n <;> rfl
private theorem uniform_nop : nop.Uniform := by intro Q y n; rfl
private theorem uniform_eq (a b : Reg) : UniformOp (@eqR a b) := by intro Q y n; rfl
private theorem uniform_lt (a b : Reg) : UniformOp (@ltR a b) := by intro Q y n; rfl
private theorem uniform_data : UniformOp (@onData) := by intro Q y n; rfl

attribute [local simp] uniform_series uniform_clear uniform_copy uniform_inc uniform_guess
  uniform_stop uniform_move uniform_nop uniform_eq uniform_lt uniform_data

private theorem uniform_bump (d : ℕ) (a : Reg) : (bump d a).Uniform := by
  rw [bump, uniform_series]
  intro b hb
  obtain rfl := (List.mem_replicate.mp hb).2
  exact uniform_inc a

private theorem uniform_guard (p : Op 48) (h : UniformOp (@p)) : (guardR (@p)).Uniform :=
  ⟨h, uniform_nop, uniform_stop false⟩

attribute [local simp] uniform_bump uniform_guard

private theorem uniform_readAt (a : Reg) : (readAt a).Uniform := by
  simp [readAt, Code.Uniform, UniformOp, relabelInst, ltR, onData, copy, clear, stop, inc, move]

private theorem uniform_split (a b c d : Reg) (k : ℕ) : (splitFrame a b c d k).Uniform := by
  simp [splitFrame, Code.Uniform, uniform_readAt]

private theorem uniform_measure : measureInput.Uniform := by simp [measureInput, Code.Uniform]
private theorem uniform_outer : outerFields.Uniform := by simp [outerFields, uniform_split]
private theorem uniform_edge : readEdge.Uniform := by simp [readEdge, uniform_split]
private theorem uniform_validate : validateEdges.Uniform := by
  simp [validateEdges, Code.Uniform, uniform_edge]

private theorem uniform_numeral (a b c d : Reg) (advance : Reg → Block)
    (h : ∀ i, (advance i).Uniform) : (numeralBit a b c d advance).Uniform := by
  simp [numeralBit, Code.Uniform, uniform_readAt, h]

private theorem uniform_compare (a b c d : Reg) (f g : Reg → Block)
    (h : ∀ i, (f i).Uniform) (k : ∀ i, (g i).Uniform) : (compareSpans a b c d f g).Uniform := by
  simp [compareSpans, Code.Uniform, uniform_numeral _ _ _ _ f h, uniform_numeral _ _ _ _ g k]

private theorem uniform_advance (a : Reg) : (advanceCurrent a).Uniform := by
  simp [advanceCurrent, Code.Uniform]

attribute [local simp] uniform_numeral uniform_compare uniform_advance

private theorem uniform_target : checkTarget.Uniform := by simp [checkTarget, Code.Uniform]
private theorem uniform_cross : crossEdge.Uniform := by simp [crossEdge, Code.Uniform]
private theorem uniform_step : walkStep.Uniform := by
  simp [walkStep, Code.Uniform, uniform_cross, uniform_edge, uniform_target]

private theorem uniform_twice (a b c : Reg) (body : Block) (h : body.Uniform) :
    (twicePlusOne a b c body).Uniform := by simp [twicePlusOne, Code.Uniform, h]

private theorem uniform_clock : clockedWalk.Uniform := by
  simp [clockedWalk, sixSteps, Code.Uniform, uniform_twice, uniform_step]

/-- **Uniform continuations of the slot walk.** Choosing any two destination labels changes
only the destinations of the assembled walk's operations and tests, never their data operands. -/
theorem walkCode_uniform : walkCode.Uniform := by
  simp [walkCode, uniform_measure, uniform_outer, uniform_validate, uniform_clock, uniform_target]

end Cslib.Complexity.USTCON.Machine
