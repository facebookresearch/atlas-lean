/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.QuadraticEquationsOverGF2MemNP

/-!
# ALGEBRAIC EQUATIONS OVER GF[2] with at most two variables per term: NP membership tests

The tests decide a system whose only common zero gives both variables the value `1`, a system with
a repeated term, a system with no common zero and a term with a repeated variable, and they
extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.QuadraticEquationsOverGF2MemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open AlgebraicEquationsOverGF2 (AlgebraicEquationsOverGF2Instance poly term var)
open QuadraticEquationsOverGF2 (quadraticEquationsOverGF2Dec quadraticEquationsOverGF2_mem_NP)

-- `x₀x₁ + 1 = 0` and `x₀ + x₁ = 0`, whose only common zero is `x₀ = x₁ = 1`.
private def both : AlgebraicEquationsOverGF2Instance := (2, [[[0, 1], []], [[0], [1]]])

private theorem both_accepted : quadraticEquationsOverGF2Dec (bitEncode both) = true := by
  unfold both
  simp only [quadraticEquationsOverGF2Dec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by
    unfold QuadraticEquationsOverGF2.WellFormed AlgebraicEquationsOverGF2.WellFormed
    decide, fun _ => 1, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_⟩ <;> simp [poly, term, var] <;> decide

-- A repeated term cancels: `x₀ + x₀ = 0` holds for every value of `x₀`.
example : quadraticEquationsOverGF2Dec
    (bitEncode ((1, [[[0], [0]]]) : AlgebraicEquationsOverGF2Instance)) = true := by
  simp only [quadraticEquationsOverGF2Dec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by
    unfold QuadraticEquationsOverGF2.WellFormed AlgebraicEquationsOverGF2.WellFormed
    decide, fun _ => 1, ?_⟩
  simp [poly, term, var]
  decide

-- `1 = 0` has no solution.
private def one : AlgebraicEquationsOverGF2Instance := (0, [[[]]])

private theorem one_rejected : quadraticEquationsOverGF2Dec (bitEncode one) = false := by
  simp only [quadraticEquationsOverGF2Dec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, u, hu⟩
  have h := hu [[]] (by simp [one])
  simp only [poly, term, List.map_cons, List.map_nil, List.prod_nil, List.sum_cons,
    List.sum_nil, add_zero, map_one] at h
  exact absurd h (by decide)

-- The term `x₀x₀` repeats a variable, so the instance is malformed.
example : quadraticEquationsOverGF2Dec
    (bitEncode ((1, [[[0, 0]]]) : AlgebraicEquationsOverGF2Instance)) = false := by
  have h : ¬ QuadraticEquationsOverGF2.WellFormed (1, [[[0, 0]]]) := by
    unfold QuadraticEquationsOverGF2.WellFormed AlgebraicEquationsOverGF2.WellFormed
    decide
  simp [quadraticEquationsOverGF2Dec, bitDecode_bitEncode, h]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode both).length ∧ R (bitEncode both, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode one).length →
      R (bitEncode one, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := quadraticEquationsOverGF2_mem_NP
  refine ⟨p, R, hR, (h _).mp both_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode one, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [one_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.QuadraticEquationsOverGF2MemNP
