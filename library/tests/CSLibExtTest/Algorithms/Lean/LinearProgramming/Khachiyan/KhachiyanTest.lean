/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.LinearProgramming.Khachiyan.Correctness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests for the correctness theorem of Khachiyan's decision procedure `lpAlgo`
(`lpAlgo_iff`, `lpAlgo_eq_decide`), proved rather than evaluated (a run takes far too many steps
to evaluate): the feasible system `x ≤ 1`, the infeasible system `x ≤ -1`, `-x ≤ 0`, the empty
system, and two malformed instances (rows of different lengths, and a right-hand side of the wrong
length). -/

open Cslib.Algorithms.Lean.LinearProgramming.Khachiyan

namespace CSLibExtTest.Algorithms.Lean.LinearProgramming.Khachiyan.KhachiyanTest

/-- The system `x ≤ 1` is feasible, with `x = 0`. -/
example : lpAlgo ([[(1, true)]], [(1, true)]) = true := by
  rw [lpAlgo_iff]
  refine ⟨by simp, rfl, [0], rfl, fun r hr => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hr
  subst hr
  simp [decodeInt]

/-- The system `x ≤ -1`, `-x ≤ 0` is infeasible. -/
example : lpAlgo ([[(1, true)], [(1, false)]], [(1, false), (0, true)]) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨-, -, x, -, hx⟩ := lpAlgo_iff.1 h
  have h0 := hx 0 (by simp)
  have h1 := hx 1 (by simp)
  simp [decodeInt] at h0 h1
  linarith

/-- The empty system is feasible. -/
example : lpAlgo ([], []) = true := by
  rw [lpAlgo_iff]
  exact ⟨by simp, rfl, [], rfl, fun r hr => by simp at hr⟩

/-- Rows of different lengths are rejected. -/
example : lpAlgo ([[(1, true)], []], [(0, true), (0, true)]) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨hrow, -⟩ := lpAlgo_iff.1 h
  simp at hrow

/-- A right-hand side of the wrong length is rejected. -/
example : lpAlgo ([[(1, true)]], []) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨-, hlen, -⟩ := lpAlgo_iff.1 h
  simp at hlen

/-- In `decide` form, the empty system is decided as feasible. -/
example : lpAlgo ([], []) = true := by
  classical
  rw [lpAlgo_eq_decide, decide_eq_true_iff]
  exact ⟨by simp, rfl, [], rfl, fun r hr => by simp at hr⟩

end CSLibExtTest.Algorithms.Lean.LinearProgramming.Khachiyan.KhachiyanTest
