/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ZeroOneILPMemNP
import Mathlib.Tactic.IntervalCases

/-!
# 0-1 INTEGER PROGRAMMING FEASIBILITY NP membership tests

The tests decide a feasible system in two variables, an infeasible system in one variable, one
coefficient written as two different pairs of naturals, a system with no inequality and many
variables, two malformed instances and an undecodable bit string, and they extract the verifier
that NP membership provides. The last two tests follow those of
`CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.ZeroOneILPMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ZeroOneILP

-- `x₀ + x₁ ≤ 1` and `-x₀ ≤ -1`: the assignment `x = (1, 0)` satisfies both.
private def feasible : ZeroOneILPInstance :=
  (2, [[(1, 0), (1, 0)], [(0, 1), (0, 0)]], [(1, 0), (0, 1)])

private theorem feasible_accepted : zeroOneILPDec (bitEncode feasible) = true := by
  classical
  simp only [zeroOneILPDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [feasible, WellFormed], [true, false], rfl, fun r hr => ?_⟩
  have hr' : r < 2 := hr
  interval_cases r <;> simp [feasible, Finset.sum_range_succ]

-- `-x₀ ≤ -1` and `x₀ ≤ 0`: no assignment satisfies both.
private def infeasible : ZeroOneILPInstance := (1, [[(0, 1)], [(1, 0)]], [(0, 1), (0, 0)])

private theorem infeasible_rejected : zeroOneILPDec (bitEncode infeasible) = false := by
  classical
  simp only [zeroOneILPDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, x, hx, h⟩
  match x, hx with
  | [c], _ =>
    have h₀ := h 0 (by decide)
    have h₁ := h 1 (by decide)
    cases c <;> simp [infeasible] at h₀ h₁

-- The coefficient `2` written as `(2, 0)` and as `(3, 1)`: `2 x₀ ≤ 1` forces `x₀ = 0` either way,
-- and `2 x₀ ≥ 1` (written `-2 x₀ ≤ -1`) forces `x₀ = 1`.
example : zeroOneILPDec (bitEncode ((1, [[(2, 0)], [(0, 2)]], [(1, 0), (0, 1)]) :
      ZeroOneILPInstance)) = false ∧
    zeroOneILPDec (bitEncode ((1, [[(3, 1)], [(1, 3)]], [(1, 0), (0, 1)]) :
      ZeroOneILPInstance)) = false := by
  classical
  simp only [zeroOneILPDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  constructor <;>
  · rintro ⟨-, x, hx, h⟩
    match x, hx with
    | [c], _ =>
      have h₀ := h 0 (by decide)
      have h₁ := h 1 (by decide)
      cases c <;> simp at h₀ h₁

example : zeroOneILPDec (bitEncode ((1, [[(2, 0)]], [(1, 0)]) : ZeroOneILPInstance)) = true ∧
    zeroOneILPDec (bitEncode ((1, [[(3, 1)]], [(1, 0)]) : ZeroOneILPInstance)) = true := by
  classical
  simp only [zeroOneILPDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨by simp [WellFormed], [false], rfl, fun r hr => by simp at hr; subst hr; simp⟩,
    ⟨by simp [WellFormed], [false], rfl, fun r hr => by simp at hr; subst hr; simp⟩⟩

-- With no inequality, every number of variables is feasible.
example : zeroOneILPDec (bitEncode ((1000, [], []) : ZeroOneILPInstance)) = true := by
  classical
  simp only [zeroOneILPDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], List.replicate 1000 false, List.length_replicate,
    fun r hr => by simp at hr⟩

-- A row with fewer entries than variables, and a missing right-hand side entry, are malformed.
example : zeroOneILPDec (bitEncode ((2, [[(1, 0)]], [(1, 0)]) : ZeroOneILPInstance)) = false := by
  classical
  simp [zeroOneILPDec, WellFormed]

example : zeroOneILPDec (bitEncode ((1, [[(1, 0)]], []) : ZeroOneILPInstance)) = false := by
  classical
  simp [zeroOneILPDec, WellFormed]

example : zeroOneILPDec [true] = false := by
  have hd : bitDecode (α := ZeroOneILPInstance) [true] = none := rfl
  simp [zeroOneILPDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode feasible).length ∧
      R (bitEncode feasible, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode infeasible).length →
      R (bitEncode infeasible, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := zeroOneILP_mem_NP
  refine ⟨p, R, hR, (h _).mp feasible_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode infeasible, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [infeasible_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.ZeroOneILPMemNP
