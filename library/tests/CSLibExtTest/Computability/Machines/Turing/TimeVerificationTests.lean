/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.Turing.TimeVerification.BoundFamilies
import CSLibExt.Computability.Machines.Turing.TimeVerification.Encoding
import CSLibExt.Computability.Machines.Turing.TimeVerification.Prefix
import Mathlib.Tactic.NormNum

/-! # Tests for the exact deterministic time-verification models -/

open Cslib.Turing.TimeVerification
open scoped NNReal

namespace CSLibExtTest.Computability.Machines.Turing.TimeVerification

-- Two left moves go beyond the first blank. One right move does not get back to the input.
private def lookLeft : MultiTape where
  signature := ⟨0, 0, 3⟩
  workCount := 0
  transition q x _ :=
    if q = 0 then (some .left, fun _ => (none, none), .inl 1)
    else if q = 1 then (some .left, fun _ => (none, none), .inl 2)
    else if q = 2 then (some .right, fun _ => (none, none), .inl 3)
    else (some .right, fun _ => (none, none), .inr x.isNone)

example : (lookLeft.run [0] 2).inputPos = -2 ∧ lookLeft.evalSteps [0] 4 = some true := by
  decide

-- After writing, two head moves return to the changed input cell. The halting step moves too.
private def overwriteInput : OneTape where
  signature := ⟨0, 1, 2⟩
  transition q x :=
    if q = 0 then (some 1, .right, .inl 1)
    else if q = 1 then (x, .left, .inl 2)
    else (x, .right, .inr (x != some 1))

example : overwriteInput.evalSteps [0] 2 = none ∧
    overwriteInput.evalSteps [0] 3 = some false ∧ (overwriteInput.run [0] 3).2 = 1 := by
  decide

private def reject : OneTape where
  signature := ⟨0, 0, 0⟩
  transition _ x := (x, .left, .inr false)

private noncomputable def bound (n : ℕ) : ℝ≥0 :=
  if n = 0 then 3 / 2 else 1

-- Rejecting counts as halting, even for a decreasing and fractional budget.
private theorem reject_bounded : reject ∈ HALT₁ bound := by
  intro w
  refine ⟨1, false, ?_, rfl⟩
  by_cases h : w.length = 0 <;> norm_num [bound, h]

example : reject ∈ HALT₁Class {bound} := by
  simp [HALT₁Class, reject_bounded]

example : ∃ C : ℕ, reject.RunsInTime (fun _ => C) :=
  (reject.constant_of_below_threshold (n₀ := 1) reject_bounded (by norm_num [bound])).2

private theorem no_zero_budget (w : List reject.signature.Input) (T : ℕ → ℝ≥0)
    (h0 : T w.length = 0) : reject ∉ HALT₁ T := by
  intro h
  obtain ⟨s, b, hle, he⟩ := h w
  rw [h0] at hle
  have hzero : (s : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
  have hs : s = 0 := by exact_mod_cast hzero
  subst s
  cases he

private def emptyBudget (n : ℕ) : ℝ≥0 := if n = 0 then 1 else 0
private def nonemptyBudget (n : ℕ) : ℝ≥0 := if n = 0 then 0 else 1

-- Every word fits one of these clocks, but no single member works for all words.
example : reject ∉ HALT₁Class {emptyBudget, nonemptyBudget} := by
  intro h
  simp only [HALT₁Class, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨T, hT, hM⟩ := h
  rcases hT with rfl | rfl
  · exact no_zero_budget [0] _ (by simp [emptyBudget]) hM
  · exact no_zero_budget [] _ (by simp [nonemptyBudget]) hM

private def acceptsEmpty : MultiTape where
  signature := ⟨0, 0, 0⟩
  workCount := 0
  transition _ x _ := (none, fun _ => (none, none), .inr x.isNone)

private def wordCode : Bool ↪ List (Fin 1) where
  toFun b := if b then [] else [0]
  inj' := by intro a b h; cases a <;> cases b <;> simp_all

-- An encoded no-instance is rejected, not left running or omitted from the specification.
example : DecidableUnder wordCode ({true} : Set Bool) := by
  refine ⟨acceptsEmpty, rfl, fun b => ⟨1, b, ?_, ?_⟩⟩
  · cases b <;> rfl
  · simp

-- Decoding preserves the exact table for both instruction formats.
example : OneTape.encoding.decode (OneTape.encoding.encode overwriteInput) =
    some overwriteInput := OneTape.encoding.decode_encode _

example : MultiTape.encoding.decode (MultiTape.encoding.encode lookLeft) =
    some lookLeft := MultiTape.encoding.decode_encode _

example : (fun n : ℕ => (n : ℝ≥0) ^ 2 + 1) ∈ polynomialBounds := by
  refine ⟨Polynomial.X ^ 2 + 1, fun n => ?_⟩
  simp

example (c : ℝ≥0) : (fun _ : ℕ => c) ∈ exponentialBounds := by
  exact ⟨c, 0, fun _ => by simp⟩

private noncomputable def expBudget (n : ℕ) : ℝ≥0 :=
  ⟨Real.exp (n : ℝ), (Real.exp_pos _).le⟩

example : expBudget ∈ exponentialBounds := by
  refine ⟨1, Polynomial.X, fun n => ?_⟩
  change Real.exp (n : ℝ) = ((1 : ℝ≥0) : ℝ) * Real.exp (Polynomial.X.eval (n : ℝ))
  simp

end CSLibExtTest.Computability.Machines.Turing.TimeVerification
