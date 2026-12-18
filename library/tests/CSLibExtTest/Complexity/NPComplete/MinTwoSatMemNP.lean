/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinTwoSatMemNP

/-!
# MINIMUM 2-SATISFIABILITY NP membership tests

The tests use the formula with the two clauses `x₀` and `¬x₀`, of which every assignment satisfies
exactly one. They decide it with the bound `1` (accepted) and `0` (rejected), and with the bound `2`
written both as its canonical binary payload and as a noncanonical one. They extract the verifier
that NP membership provides and check that it accepts a short certificate for the bound `1`,
rejects every short certificate for the bound `0`, and accepts a short certificate for the
noncanonical input.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinTwoSatMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinTwoSat
open Cslib.Logic.LegacyPL

-- The clauses `x₀` and `¬x₀`.
private def φ : CNF := [[(0, true)], [(0, false)]]

-- Setting `x₀` to false satisfies only the second clause.
private theorem bound_one_accepted :
    minTwoSatDec (bitEncode ((1, φ, 1) : MinTwoSatInstance)) = true := by
  classical
  simp only [minTwoSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, φ], [false], rfl, {1}, by simp [φ], by simp, ?_⟩
  intro j hj
  have hj' : j < 2 := by simpa [φ] using hj
  match j, hj' with
  | 0, _ => simp [φ]
  | 1, _ => simp [φ]

-- Every assignment satisfies one clause, so the bound `0` is never met.
private theorem bound_zero_rejected :
    minTwoSatDec (bitEncode ((1, φ, 0) : MinTwoSatInstance)) = false := by
  classical
  simp only [minTwoSatDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, assign, -, S, -, hS, h⟩
  obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
  have h₀ := h 0 (by simp [φ])
  have h₁ := h 1 (by simp [φ])
  simp only [φ, List.getD_cons_zero, List.getD_cons_succ, CNFClause.satisfies_def,
    List.mem_singleton, exists_eq_left, Finset.notMem_empty, iff_false] at h₀ h₁
  cases hv : assign.getD 0 false <;> simp_all

-- The bound `2`, written as the noncanonical payload `[false]` instead of `[false, true]`.
private theorem noncanonical_bound_accepted :
    minTwoSatDec (delimit (bitEncode (1 : ℕ)) ++ (delimit (bitEncode φ) ++ [false])) = true := by
  classical
  have hd : bitDecode (α := MinTwoSatInstance)
      (delimit (bitEncode (1 : ℕ)) ++ (delimit (bitEncode φ) ++ [false])) = some (1, φ, 2) := rfl
  simp only [minTwoSatDec, hd, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, φ], [false], rfl, {1}, by simp [φ], by simp, ?_⟩
  intro j hj
  have hj' : j < 2 := by simpa [φ] using hj
  match j, hj' with
  | 0, _ => simp [φ]
  | 1, _ => simp [φ]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode ((1, φ, 1) : MinTwoSatInstance)).length ∧
      R (bitEncode ((1, φ, 1) : MinTwoSatInstance), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode ((1, φ, 0) : MinTwoSatInstance)).length →
      R (bitEncode ((1, φ, 0) : MinTwoSatInstance), w) = false) ∧
    (∃ w : List Bool, w.length ≤
        p.eval (delimit (bitEncode (1 : ℕ)) ++ (delimit (bitEncode φ) ++ [false])).length ∧
      R (delimit (bitEncode (1 : ℕ)) ++ (delimit (bitEncode φ) ++ [false]), w) = true) := by
  obtain ⟨p, R, hR, h⟩ := minTwoSat_mem_NP
  refine ⟨p, R, hR, (h _).mp bound_one_accepted, fun w hw => ?_,
    (h _).mp noncanonical_bound_accepted⟩
  cases hr : R (bitEncode ((1, φ, 0) : MinTwoSatInstance), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [bound_zero_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MinTwoSatMemNP
