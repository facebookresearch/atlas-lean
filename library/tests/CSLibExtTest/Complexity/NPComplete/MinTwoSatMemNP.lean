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

The tests use the formula with the clauses `x₀ ∨ x₁`, `¬x₀` and `¬x₁` over two variables: setting
both variables to true satisfies only the first clause, and every assignment satisfies at least one
clause. They decide it with the bound `1` (accepted) and `0` (rejected), and with the bound `1` and
the number of variables `2` written as the noncanonical binary payload `[false]`. They extract the
verifier that NP membership provides and check that it accepts a short certificate for the bound
`1`, rejects every short certificate for the bound `0`, and accepts a short certificate for the
noncanonical input.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinTwoSatMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinTwoSat
open Cslib.Logic.LegacyPL

-- The clauses `x₀ ∨ x₁`, `¬x₀` and `¬x₁`.
private def φ : CNF := [[(0, true), (1, true)], [(0, false)], [(1, false)]]

-- Setting both variables to true satisfies only the first clause.
private theorem bound_one_accepted :
    minTwoSatDec (bitEncode ((2, φ, 1) : MinTwoSatInstance)) = true := by
  classical
  simp only [minTwoSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, φ], [true, true], rfl, {0}, by simp [φ], by simp, ?_⟩
  intro j hj
  have hj' : j < 3 := by simpa [φ] using hj
  match j, hj' with
  | 0, _ => simp [φ]
  | 1, _ => simp [φ]
  | 2, _ => simp [φ]

-- Every assignment satisfies `x₀ ∨ x₁` or `¬x₀`, so the bound `0` is never met.
private theorem bound_zero_rejected :
    minTwoSatDec (bitEncode ((2, φ, 0) : MinTwoSatInstance)) = false := by
  classical
  simp only [minTwoSatDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, assign, -, S, -, hS, h⟩
  obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
  have h₀ := h 0 (by simp [φ])
  have h₁ := h 1 (by simp [φ])
  simp only [φ, List.getD_cons_zero, List.getD_cons_succ, CNFClause.satisfies_def,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, Finset.notMem_empty, iff_false] at h₀ h₁
  cases hv : assign.getD 0 false <;> simp_all

-- The number of variables `2`, written as the noncanonical payload `[false]` instead of
-- `[false, true]`.
private theorem noncanonical_variables_accepted :
    minTwoSatDec (delimit [false] ++ (delimit (bitEncode φ) ++ bitEncode (1 : ℕ))) = true := by
  have hd : bitDecode (α := MinTwoSatInstance)
      (delimit [false] ++ (delimit (bitEncode φ) ++ bitEncode (1 : ℕ))) = some (2, φ, 1) := rfl
  rw [← bound_one_accepted]
  simp only [minTwoSatDec, hd, bitDecode_bitEncode]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode ((2, φ, 1) : MinTwoSatInstance)).length ∧
      R (bitEncode ((2, φ, 1) : MinTwoSatInstance), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode ((2, φ, 0) : MinTwoSatInstance)).length →
      R (bitEncode ((2, φ, 0) : MinTwoSatInstance), w) = false) ∧
    (∃ w : List Bool, w.length ≤
        p.eval (delimit [false] ++ (delimit (bitEncode φ) ++ bitEncode (1 : ℕ))).length ∧
      R (delimit [false] ++ (delimit (bitEncode φ) ++ bitEncode (1 : ℕ)), w) = true) := by
  obtain ⟨p, R, hR, h⟩ := minTwoSat_mem_NP
  refine ⟨p, R, hR, (h _).mp bound_one_accepted, fun w hw => ?_,
    (h _).mp noncanonical_variables_accepted⟩
  cases hr : R (bitEncode ((2, φ, 0) : MinTwoSatInstance), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [bound_zero_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MinTwoSatMemNP
